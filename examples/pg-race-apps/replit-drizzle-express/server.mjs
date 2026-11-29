// Standard Replit Fullstack Default: Express + Drizzle ORM + pg.Pool + serial() + defaultNow() + RETURNING.
// Zero knowledge of everystate. Reads DATABASE_URL / PGHOST / PGPORT automatically.
// Mode: DRIZZLE_MODE=buggy (plain tx.select) | fixed (tx.select().for("update")).
import express from 'express';
import pg from 'pg';
import { drizzle } from 'drizzle-orm/node-postgres';
import { eq, sql } from 'drizzle-orm';
import { pgTable, serial, integer, text, timestamp } from 'drizzle-orm/pg-core';

const workspaces = pgTable('workspaces', {
  id: serial('id').primaryKey(),
  name: text('name').notNull(),
  seatsUsed: integer('seats_used').notNull(),
  seatLimit: integer('seat_limit').notNull(),
  updatedAt: timestamp('updated_at').defaultNow().notNull(),
});

const seatGrants = pgTable('seat_grants', {
  id: serial('id').primaryKey(),
  workspaceId: integer('workspace_id').notNull(),
  memberEmail: text('member_email').notNull(),
  createdAt: timestamp('created_at').defaultNow().notNull(),
});

// Standard Replit project pool: reads DATABASE_URL (or PGHOST/PGPORT/PGUSER/PGPASSWORD/PGDATABASE)
const pool = new pg.Pool({ connectionString: process.env.DATABASE_URL, max: 10 });
const db = drizzle(pool);
const MODE = process.env.DRIZZLE_MODE ?? 'buggy';
const PORT = Number(process.env.PORT ?? 18089);

const app = express();
app.use(express.json());

app.post('/allocate', async (req, res) => {
  const workspaceId = Number(req.body.workspace_id);
  const memberEmail = String(req.body.member_email);
  try {
    const result = await db.transaction(async (tx) => {
      const baseQuery = tx
        .select()
        .from(workspaces)
        .where(eq(workspaces.id, workspaceId))
        .limit(1);
      const [ws] = MODE === 'fixed' ? await baseQuery.for('update') : await baseQuery;
      if (!ws || ws.seatsUsed >= ws.seatLimit) {
        return { error: 'seat_limit_reached', status: 409 };
      }
      await tx
        .update(workspaces)
        .set({ seatsUsed: ws.seatsUsed + 1, updatedAt: sql`now()` })
        .where(eq(workspaces.id, workspaceId))
        .returning({ id: workspaces.id, seatsUsed: workspaces.seatsUsed });
      const [grant] = await tx
        .insert(seatGrants)
        .values({ workspaceId, memberEmail })
        .returning({ id: seatGrants.id, workspaceId: seatGrants.workspaceId });
      return { ok: true, grantId: grant.id, status: 200 };
    });
    res.status(result.status).json(result);
  } catch (err) {
    res.status(500).json({ error: String(err) });
  }
});

app.listen(PORT, '127.0.0.1');
