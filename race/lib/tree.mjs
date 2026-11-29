// A writer's program, learned from real executions: a tree whose nodes are the statements the
// writer sent and whose edges are labelled with what Postgres answered. The code itself is never
// parsed; two runs that got the same answers took the same path, so a path is a list of
// (statement, observation) pairs and the tree is their union.
import { sig } from './sqlir.mjs';

export class Tree {
  constructor() {
    this.nodes = []; // { id, writer, ir, sig, kids: Map(obs -> id) }
    this.roots = new Map(); // writer -> id
    this.conflicts = [];
  }
  node(writer, ir) {
    const n = { id: this.nodes.length + 1, writer, ir, sig: sig(ir), kids: new Map() };
    this.nodes.push(n);
    return n;
  }
  get(id) {
    return this.nodes[id - 1];
  }
  /** Adds one real path; returns how many new edges it contributed. */
  add(writer, steps) {
    let added = 0;
    if (!steps.length) return 0;
    let cur;
    if (!this.roots.has(writer)) {
      cur = this.node(writer, steps[0].ir);
      this.roots.set(writer, cur.id);
      added++;
    } else cur = this.get(this.roots.get(writer));
    for (let i = 0; i < steps.length; i++) {
      const { ir, obs } = steps[i];
      if (sig(ir) !== cur.sig) {
        this.conflicts.push({ writer, at: i, expected: cur.sig, got: sig(ir) });
        return added;
      }
      const nextIr = i + 1 < steps.length ? steps[i + 1].ir : { k: 'end' };
      if (!cur.kids.has(obs)) {
        cur.kids.set(obs, this.node(writer, nextIr).id);
        added++;
      }
      cur = this.get(cur.kids.get(obs));
    }
    return added;
  }
  size() {
    return this.nodes.length;
  }
}
