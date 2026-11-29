// Classifies one SQL statement, as the application sent it, into the small set of operations the
// Postgres model understands. Anything else becomes { k: 'other' } and is reported as unmodelled.
const ISO = { 'read committed': 'rc', 'repeatable read': 'rr', serializable: 'ser', 'read uncommitted': 'rc' };

const norm = (s) => s.replace(/--[^\n]*|\/\*[\s\S]*?\*\//g, ' ').replace(/\s+/g, ' ').trim().replace(/;$/, '');

function literal(tok, params) {
  tok = tok.trim();
  const m = tok.match(/^\$(\d+)(::\w+(\[\])?)?$/);
  if (m) return params[Number(m[1]) - 1];
  const s = tok.match(/^'((?:[^']|'')*)'(::\w+)?$/);
  if (s) return s[1].replace(/''/g, "'");
  if (/^-?\d+$/.test(tok)) return Number(tok);
  return undefined;
}

/** The set of statuses a WHERE clause on the status column accepts, or null when it does not constrain it. */
function guardOf(where, col, params) {
  const c = `(?:\\w+\\.)?${col}`;
  let m = where.match(new RegExp(`${c} ?= ?ANY ?\\( ?(\\$\\d+)(?:::\\w+\\[\\])? ?\\)`, 'i'));
  if (m) return [...literal(m[1], params)].map(String).sort();
  m = where.match(new RegExp(`${c} IN ?\\(([^)]*)\\)`, 'i'));
  if (m) return m[1].split(',').map((t) => String(literal(t, params))).sort();
  m = where.match(new RegExp(`${c} ?= ?('(?:[^']|'')*'|\\$\\d+)`, 'i'));
  if (m) return [String(literal(m[1], params))];
  m = where.match(new RegExp(`${c} ?(?:<>|!=) ?('(?:[^']|'')*'|\\$\\d+)`, 'i'));
  if (m) return { not: [String(literal(m[1], params))] };
  m = where.match(new RegExp(`${c} NOT IN ?\\(([^)]*)\\)`, 'i'));
  if (m) return { not: m[1].split(',').map((t) => String(literal(t, params))).sort() };
  return null;
}

export function classify(sql, params, fx, unique = {}) {
  const s = norm(sql);
  const u = s.toUpperCase();
  let m;
  if ((m = s.match(/^(?:BEGIN|START TRANSACTION)(?: TRANSACTION| WORK)?(?: ISOLATION LEVEL (READ COMMITTED|REPEATABLE READ|SERIALIZABLE|READ UNCOMMITTED))?/i)))
    return { k: 'begin', iso: m[1] ? ISO[m[1].toLowerCase()] : 'rc' };
  if ((m = s.match(/^SET TRANSACTION ISOLATION LEVEL (READ COMMITTED|REPEATABLE READ|SERIALIZABLE|READ UNCOMMITTED)/i)))
    return { k: 'setiso', iso: ISO[m[1].toLowerCase()] };
  if (/^(COMMIT|END)( WORK| TRANSACTION)?$/.test(u)) return { k: 'commit' };
  if (/^(ROLLBACK|ABORT)( WORK| TRANSACTION)?$/.test(u)) return { k: 'rollback' };

  const T = fx.table;
  if ((m = s.match(new RegExp(`^SELECT (.+?) FROM ${T}(?: \\w+)? WHERE (.+?)( FOR (?:NO KEY )?UPDATE| FOR (?:KEY )?SHARE)?( NOWAIT| SKIP LOCKED)?$`, 'i')))) {
    const lock = m[3] ? (/UPDATE/i.test(m[3]) ? 'update' : 'share') : null;
    if (lock === 'share' || m[4]) return { k: 'other', why: `unsupported locking clause: ${(m[3] ?? '') + (m[4] ?? '')}`, sql: s };
    const g = guardOf(m[2], fx.col, params);
    return { k: 'select', fu: lock === 'update', guard: g };
  }
  if ((m = s.match(new RegExp(`^UPDATE ${T}(?: \\w+)? SET (.+?) WHERE (.+?)(?: RETURNING .+)?$`, 'i')))) {
    const set = m[1].match(new RegExp(`(?:^|, ?)${fx.col} ?= ?('(?:[^']|'')*'|\\$\\d+(?:::\\w+)?)`, 'i'));
    const to = set ? String(literal(set[1], params)) : null;
    return { k: 'update', to, guard: guardOf(m[2], fx.col, params) };
  }
  if ((m = s.match(/^INSERT INTO (\w+) ?\(([^)]*)\) VALUES ?\(([^)]*)\)( ON CONFLICT(?: ?\([^)]*\))? DO NOTHING)?(?: RETURNING .+)?$/i))) {
    const table = m[1];
    const cols = m[2].split(',').map((c) => c.trim().toLowerCase());
    const vals = m[3].split(',');
    const idx = (unique[table] ?? []).map((d) => d.match(/\(([^)]*)\)\s*$/)?.[1]?.split(',').map((c) => c.trim().toLowerCase()));
    const keyCols = idx.find((ks) => ks && ks.every((k) => cols.includes(k)));
    if (table !== T && keyCols) {
      const key = keyCols.map((k) => String(literal(vals[cols.indexOf(k)], params))).join('|');
      return { k: 'insert', table, key: `${table}:${key}`, onc: Boolean(m[4]) };
    }
    if (table !== T) return { k: 'other', why: 'insert into a table without a unique key: no effect on the machine', sql: s, benign: true };
  }
  if (/^SELECT /i.test(s) && !new RegExp(`\\b${T}\\b`, 'i').test(s)) return { k: 'other', sql: s, benign: true };
  return { k: 'other', why: 'statement not understood', sql: s };
}

/** A stable text for a statement, used as the identity of a node in a writer's program tree. */
export function sig(ir) {
  switch (ir.k) {
    case 'begin':
    case 'setiso':
      return `${ir.k}:${ir.iso}`;
    case 'select':
      return `select:${ir.fu ? 'fu' : 'plain'}`;
    case 'update':
      return `update:${ir.to}:${JSON.stringify(ir.guard)}`;
    case 'insert':
      return `insert:${ir.key}:${ir.onc ? 'onc' : 'plain'}`;
    case 'effect':
      return `effect:${ir.name}`;
    case 'other':
      return `other:${ir.sql}`;
    default:
      return ir.k;
  }
}
