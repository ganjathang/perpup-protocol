// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Shared fixtures of the client tests: message decoding, account images and an in-memory command context.
import assert from 'node:assert/strict';
import {mkdtempSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {Keypair, decodeBase58, encodeBase58} from '../lib/solana.mjs';
import {devnetDeployment} from '../lib/perpup.mjs';

/** Decodes a compiled message back into instructions (resolving lookup tables), to check compilation semantically. */
export function decodeMessage(msg, tables = []) {
  let o = 0;
  const v0 = msg[0] === 0x80;
  if (v0) o += 1;
  const header = [...msg.subarray(o, o + 3)]; o += 3;
  const len = () => { let n = 0; let shift = 0; for (;;) { const b = msg[o++]; n |= (b & 0x7f) << shift; if (!(b & 0x80)) return n; shift += 7; } };
  const nKeys = len();
  const keys = []; for (let i = 0; i < nKeys; i += 1) { keys.push(encodeBase58(msg.subarray(o, o + 32))); o += 32; }
  o += 32;
  const ixs = [];
  for (let n = len(); n > 0; n -= 1) {
    const program = msg[o++];
    const accounts = [...msg.subarray(o + 1, o + 1 + len())]; o += accounts.length;
    const dl = len(); const data = msg.subarray(o, o + dl); o += dl;
    ixs.push({program, accounts, data});
  }
  const writableLoaded = []; const readonlyLoaded = [];
  if (v0) {
    for (let n = len(); n > 0; n -= 1) {
      const table = encodeBase58(msg.subarray(o, o + 32)); o += 32;
      const t = tables.find(x => x.key === table);
      const w = [...msg.subarray(o + 1, o + 1 + len())]; o += w.length;
      const r = [...msg.subarray(o + 1, o + 1 + len())]; o += r.length;
      writableLoaded.push(...w.map(i => t.addresses[i])); readonlyLoaded.push(...r.map(i => t.addresses[i]));
    }
  }
  assert.equal(o, msg.length, 'message fully consumed');
  const all = [...keys, ...writableLoaded, ...readonlyLoaded];
  const [sigs, roSigned, roUnsigned] = header;
  const writable = i => (i < keys.length ? (i < sigs ? i < sigs - roSigned : i < keys.length - roUnsigned) : i < keys.length + writableLoaded.length);
  return ixs.map(x => ({programId: all[x.program], data: Buffer.from(x.data),
    keys: x.accounts.map(i => ({pubkey: all[i], isSigner: i < sigs, isWritable: writable(i)}))}));
}

export const MINT = 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN';

/** A curve account image for the command tests. */
export function curveImage({phase = 0, reopened = false, vQuote = 0n, vShares = 0n, reserve = 0n, splitBump = 254} = {}) {
  const d = Buffer.alloc(288);
  d.write('PUCURVE1', 0, 'latin1'); d[8] = phase; d[10] = reopened ? 1 : 0; d[11] = splitBump;
  d.writeBigUInt64LE(vQuote, 112); d.writeBigUInt64LE(vShares, 120); d.writeBigUInt64LE(reserve, 128);
  return d;
}
export const tokenImage = amount => { const d = Buffer.alloc(165); d.writeBigUInt64LE(amount, 64); return d; };
export const mintImage = supply => { const d = Buffer.alloc(82); d.writeBigUInt64LE(supply, 36); return d; };

/**
 * A command context over in-memory accounts: `accounts` maps an address to `{owner, data}`; every simulation is
 * recorded in `sims` and answered with `simulation` (a value, or a function of the call number; without an
 * `accounts` field the requested accounts come back unchanged); `reads` lists the
 * keys of every account read, one entry per call.
 */
export async function commandContext({accounts = {}, opts = {}, simulation = {err: null, logs: []}, slot = 1000} = {}) {
  const wallet = Keypair.generate();
  const file = join(mkdtempSync(join(tmpdir(), 'client-cmd-')), 'id.json');
  writeFileSync(file, JSON.stringify([...wallet.secretKey]));
  const ids = devnetDeployment();
  const sims = []; const reads = [];
  const conn = {
    getAccountInfo: async key => { reads.push([key]); return accounts[key] ?? null; },
    getMultipleAccounts: async keys => { reads.push(keys); return {context: {slot}, value: keys.map(key => accounts[key] ?? null)}; },
    getLatestBlockhash: async () => ({blockhash: Keypair.generate().publicKey, lastValidBlockHeight: 10}),
    getSlot: async () => slot,
    simulate: async (wire, o) => {
      sims.push({wire, opts: o});
      const r = typeof simulation === 'function' ? simulation(sims.length) : simulation;
      // Unless the test states the post-states, the simulation leaves every requested account as it is.
      return 'accounts' in r ? r : {...r, accounts: o?.addresses ? o.addresses.map(k => accounts[k]?.data ?? null) : null};
    },
  };
  return {cx: {ids, conn, opts: {keypair: file, ...opts}}, wallet, ids, sims, reads, accounts};
}

/** Runs `fn` and returns what it printed with console.log. */
export async function printed(fn) {
  const lines = []; const original = console.log;
  console.log = (...a) => lines.push(a.join(' '));
  try { await fn(); } finally { console.log = original; }
  return lines;
}

/** A Core portfolio image: `totalIm` in the header and one leg in slot 0 (`leg` null for no leg at all). */
export function portfolioImage({totalIm = 0n, leg = null} = {}) {
  const d = Buffer.alloc(976);
  d.writeBigUInt64LE(totalIm, 104);
  if (leg) {
    d[144] = 1; d[145] = leg.side ?? 1;
    decodeBase58(leg.market, 32).copy(d, 160);
    d.writeBigUInt64LE(leg.rawBasis ?? 5n, 192);
    d.writeBigUInt64LE(leg.posPnl ?? 0n, 208);
  }
  return d;
}

/** A Core market image: status at 4 and the last oracle slot at 88. */
export function marketImage({status = 0, lastOracleSlot = 0n} = {}) {
  const d = Buffer.alloc(464);
  d[4] = status; d.writeBigUInt64LE(lastOracleSlot, 88);
  return d;
}
