// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Pure construction of the round transaction: [Ed25519(A), Observe(A), Ed25519(B), Observe(B), Aggregate(A, B)],
// compiled to a legacy message exactly as solana-message Message::new orders keys (payer first, then writable
// signers, readonly signers, writable and readonly non-signers, each group in key byte order).
import {
  ED25519_PROGRAM, INSTRUCTIONS_SYSVAR, RENT_SYSVAR, SYSTEM_PROGRAM, ed25519InstructionData, encodeAddress, encodeObservation,
  key32, marketFeedAddress, recordAddress,
} from './message.mjs';

export const PACKET_DATA_SIZE = 1232;
export const OP_OBSERVE = 0;
export const OP_AGGREGATE = 1;

const meta = (pubkey, isSigner, isWritable) => ({pubkey: key32(pubkey, 'account'), isSigner, isWritable});

export function observeInstruction(program, payer, record) {
  return {programId: key32(program, 'program'), data: Buffer.from([OP_OBSERVE]), accounts: [
    meta(payer, true, true), meta(record, false, true), meta(INSTRUCTIONS_SYSVAR, false, false),
    meta(SYSTEM_PROGRAM, false, false), meta(RENT_SYSVAR, false, false)]};
}

export function aggregateInstruction(program, payer, feed, recordA, recordB) {
  return {programId: key32(program, 'program'), data: Buffer.from([OP_AGGREGATE]), accounts: [
    meta(payer, true, true), meta(feed, false, true), meta(recordA, false, false), meta(recordB, false, false),
    meta(SYSTEM_PROGRAM, false, false), meta(RENT_SYSVAR, false, false)]};
}

export function ed25519Instruction(publicKey, signature, message) {
  return {programId: key32(ED25519_PROGRAM, 'ed25519'), accounts: [], data: ed25519InstructionData(publicKey, signature, message)};
}

export function compactU16(n) {
  if (!Number.isInteger(n) || n < 0 || n > 0xffff) throw new Error('compact-u16 out of range');
  const out = [];
  for (;;) {
    const low = n & 0x7f;
    n >>= 7;
    if (n === 0) { out.push(low); return Buffer.from(out); }
    out.push(low | 0x80);
  }
}

/** Legacy message bytes for `instructions` paid by `payer` (key bytes) with `recentBlockhash` (32 bytes). */
export function compileMessage(instructions, payer, recentBlockhash) {
  const keys = new Map();
  const touch = (pubkey, isSigner, isWritable) => {
    const id = pubkey.toString('hex');
    const k = keys.get(id) ?? {pubkey, isSigner: false, isWritable: false};
    k.isSigner ||= isSigner;
    k.isWritable ||= isWritable;
    keys.set(id, k);
  };
  touch(payer, true, true);
  for (const ix of instructions) {
    touch(ix.programId, false, false);
    for (const a of ix.accounts) touch(a.pubkey, a.isSigner, a.isWritable);
  }
  const payerId = payer.toString('hex');
  const rest = [...keys.values()].filter(k => k.pubkey.toString('hex') !== payerId)
    .sort((a, b) => Buffer.compare(a.pubkey, b.pubkey));
  const group = (s, w) => rest.filter(k => k.isSigner === s && k.isWritable === w);
  const ordered = [keys.get(payerId), ...group(true, true), ...group(true, false), ...group(false, true), ...group(false, false)];
  const index = new Map(ordered.map((k, i) => [k.pubkey.toString('hex'), i]));
  const signers = ordered.filter(k => k.isSigner);
  const header = Buffer.from([signers.length, signers.filter(k => !k.isWritable).length,
    ordered.filter(k => !k.isSigner && !k.isWritable).length]);
  const parts = [header, compactU16(ordered.length), ...ordered.map(k => k.pubkey), key32(recentBlockhash, 'blockhash'),
    compactU16(instructions.length)];
  for (const ix of instructions) {
    const accounts = Buffer.from(ix.accounts.map(a => index.get(a.pubkey.toString('hex'))));
    parts.push(Buffer.from([index.get(ix.programId.toString('hex'))]), compactU16(accounts.length), accounts,
      compactU16(ix.data.length), ix.data);
  }
  return {message: Buffer.concat(parts), signerKeys: signers.map(k => k.pubkey)};
}

/** Wire transaction from a compiled message and one signature per signer, in signer order. */
export function serializeTransaction(message, signatures) {
  if (signatures.some(s => s.length !== 64)) throw new Error('signature must be 64 bytes');
  const wire = Buffer.concat([compactU16(signatures.length), ...signatures, message]);
  if (wire.length > PACKET_DATA_SIZE) throw new Error(`transaction is ${wire.length} bytes, above ${PACKET_DATA_SIZE}`);
  return wire;
}

/**
 * The publisher's round transaction for two observations of one mint. `sign(bytes)` returns the publisher's
 * 64-byte Ed25519 signature; the publisher is also the fee payer. Returns the wire bytes, the transaction
 * signature (its id) and the addresses it writes.
 */
export function buildRoundTransaction({program, publisher, observations, recentBlockhash, sign}) {
  if (observations.length !== 2 || observations[0].venue === observations[1].venue) throw new Error('two observations of different venues');
  const [a, b] = observations;
  if (!key32(a.mint, 'mint').equals(key32(b.mint, 'mint'))) throw new Error('observations of two mints');
  const pub = key32(publisher, 'publisher');
  const instructions = [];
  const records = [];
  for (const o of observations) {
    if (!key32(o.program, 'program').equals(key32(program, 'program'))) throw new Error('observation for another program');
    const message = encodeObservation(o);
    const record = recordAddress(program, o.mint, o.venue);
    records.push(record);
    instructions.push(ed25519Instruction(pub, sign(message), message), observeInstruction(program, pub, record));
  }
  const feed = marketFeedAddress(program, a.mint);
  instructions.push(aggregateInstruction(program, pub, feed, records[0], records[1]));
  const {message, signerKeys} = compileMessage(instructions, pub, recentBlockhash);
  if (signerKeys.length !== 1) throw new Error('only the publisher signs');
  const signature = sign(message);
  const wire = serializeTransaction(message, [signature]);
  return {wire, message, signature: encodeAddress(signature), records: records.map(encodeAddress), feed: encodeAddress(feed)};
}

/**
 * The fee payer and the programs a legacy wire transaction invokes, or null when the bytes are not exactly one that
 * Solana itself would deserialise and sanitise: canonical compact-u16 lengths, a packet no larger than
 * PACKET_DATA_SIZE, a header whose signer and read-only counts fit the account table with a writable fee payer,
 * distinct account keys, every index inside the table, a program that is not the fee payer, at most
 * MAX_INSTRUCTIONS instructions of at most MAX_INSTRUCTION_ACCOUNTS accounts each, and no byte missing or left over. Used to tell whose packet a journal entry is before it is rebroadcast: a key that only appears in the
 * account table is not an invocation.
 */
export const MAX_INSTRUCTIONS = 64;
export const MAX_INSTRUCTION_ACCOUNTS = 255;
export function readWireTransaction(wire) {
  if (!Buffer.isBuffer(wire) || wire.length > PACKET_DATA_SIZE) return null;
  let at = 0;
  // Solana's short_vec: seven bits per byte, at most three bytes, no trailing zero byte, value within u16.
  const compact = () => {
    let value = 0;
    for (let i = 0; i < 3; i++) {
      const byte = wire[at++];
      if (byte === undefined) return null;
      value |= (byte & 0x7f) << (7 * i);
      if ((byte & 0x80) === 0) return (i > 0 && byte === 0) || value > 0xffff ? null : value;
    }
    return null;
  };
  const take = n => { if (n === null || at + n > wire.length) return null; at += n; return wire.subarray(at - n, at); };
  const signatures = compact();
  if (!signatures || take(64 * signatures) === null) return null;
  const header = take(3);
  const keyCount = header === null ? null : compact();
  const table = keyCount ? take(32 * keyCount) : null;
  if (table === null || take(32) === null) return null;
  const [required, readonlySigned, readonlyUnsigned] = header;
  if (required !== signatures || readonlySigned >= required || required + readonlyUnsigned > keyCount) return null;
  const key = i => Buffer.from(table.subarray(32 * i, 32 * i + 32));
  if (new Set(Array.from({length: keyCount}, (_, i) => key(i).toString('hex'))).size !== keyCount) return null;
  const instructions = compact();
  if (!instructions || instructions > MAX_INSTRUCTIONS) return null;
  const invoked = [];
  for (let i = 0; i < instructions; i++) {
    const program = take(1);
    if (program === null || program[0] === 0 || program[0] >= keyCount) return null;
    const accounts = take(compact());
    if (accounts === null || accounts.length > MAX_INSTRUCTION_ACCOUNTS || accounts.some(index => index >= keyCount) || take(compact()) === null) return null;
    invoked.push(key(program[0]));
  }
  return at === wire.length ? {payer: key(0), invoked} : null;
}
