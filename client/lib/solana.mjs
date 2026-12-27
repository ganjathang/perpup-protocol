// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * A minimal, dependency-free Solana client: base58, keypairs, program-derived addresses, legacy and v0 message
 * compilation (with address lookup tables), signing, and the JSON-RPC calls the PerpUp client and rehearsal need.
 * It uses only Node's standard library (`node:crypto` Ed25519 and global `fetch`), so it can be read in one sitting
 * and runs without installing anything.
 *
 * Instructions are plain objects `{programId, keys: [{pubkey, isSigner, isWritable}], data}` with base58 strings for
 * every address and a Buffer for the data.
 */
import {createHash, createPrivateKey, createPublicKey, generateKeyPairSync, sign as edSign} from 'node:crypto';
import {readFileSync} from 'node:fs';

const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const PKCS8_ED25519_PREFIX = Buffer.from('302e020100300506032b657004220420', 'hex');

/** Base58 text of a byte buffer. */
export function encodeBase58(bytes) {
  const b = Buffer.from(bytes);
  let value = BigInt(`0x${b.toString('hex') || '0'}`);
  let text = '';
  while (value > 0n) { text = ALPHABET[Number(value % 58n)] + text; value /= 58n; }
  for (const byte of b) { if (byte !== 0) break; text = `1${text}`; }
  return text;
}

/** Bytes of base58 text; `size` (for example 32) is enforced when given. */
export function decodeBase58(text, size) {
  let value = 0n;
  for (const ch of text) {
    const digit = ALPHABET.indexOf(ch);
    if (digit < 0) throw new Error(`not base58: ${text}`);
    value = value * 58n + BigInt(digit);
  }
  const bytes = [];
  while (value > 0n) { bytes.unshift(Number(value & 0xffn)); value >>= 8n; }
  for (const ch of text) { if (ch !== '1') break; bytes.unshift(0); }
  if (size !== undefined && bytes.length !== size) throw new Error(`expected ${size} bytes: ${text}`);
  return Buffer.from(bytes);
}

/** 32 key bytes from a base58 string or a 32-byte buffer. */
export const keyBytes = key => (typeof key === 'string' ? decodeBase58(key, 32) : Buffer.from(key));

// Ed25519 point decoding (RFC 8032): an address is on the curve when x^2 = (y^2 - 1) / (d y^2 + 1) has a square root.
const P = 2n ** 255n - 19n;
const modPow = (b, e) => { let r = 1n; b %= P; for (; e > 0n; e >>= 1n, b = (b * b) % P) if (e & 1n) r = (r * b) % P; return r; };
const D = (-121665n * modPow(121666n, P - 2n) % P + P) % P;

/** True when 32 bytes decode as an Ed25519 point (such an address could have a private key; a PDA must not). */
export function isOnCurve(bytes) {
  const y = BigInt(`0x${Buffer.from(bytes).reverse().toString('hex')}`) & ((1n << 255n) - 1n);
  const y2 = (y * y) % P;
  const u = (y2 - 1n + P) % P;
  const v = (D * y2 + 1n) % P;
  const x2 = (u * modPow(v, P - 2n)) % P;
  return x2 === 0n || modPow(x2, (P - 1n) / 2n) === 1n;
}

/** The canonical program-derived address of `seeds` under `programId`: `{address, bump}` (address as base58). */
export function findProgramAddress(seeds, programId) {
  const program = keyBytes(programId);
  for (let bump = 255; bump >= 0; bump -= 1) {
    const h = createHash('sha256');
    for (const s of seeds) h.update(Buffer.from(s));
    h.update(Buffer.from([bump])).update(program).update('ProgramDerivedAddress');
    const candidate = h.digest();
    if (!isOnCurve(candidate)) return {address: encodeBase58(candidate), bump};
  }
  throw new Error('no viable bump');
}

/** An Ed25519 keypair: `publicKey` (base58), `secretKey` (64 bytes: seed then public key) and `sign(bytes)`. */
export class Keypair {
  constructor(seed) {
    this.seed = Buffer.from(seed);
    this.privateKey = createPrivateKey({key: Buffer.concat([PKCS8_ED25519_PREFIX, this.seed]), format: 'der', type: 'pkcs8'});
    this.publicKeyBytes = createPublicKey(this.privateKey).export({format: 'der', type: 'spki'}).subarray(-32);
    this.publicKey = encodeBase58(this.publicKeyBytes);
  }
  get secretKey() { return Buffer.concat([this.seed, this.publicKeyBytes]); }
  sign(bytes) { return edSign(null, Buffer.from(bytes), this.privateKey); }
  static generate() {
    const {privateKey} = generateKeyPairSync('ed25519');
    return new Keypair(privateKey.export({format: 'der', type: 'pkcs8'}).subarray(-32));
  }
  /** From 64 bytes (seed, public key); the public half must match the seed. */
  static fromSecretKey(bytes) {
    const kp = new Keypair(Buffer.from(bytes).subarray(0, 32));
    if (!kp.publicKeyBytes.equals(Buffer.from(bytes).subarray(32, 64))) throw new Error('secret key: public half does not match the seed');
    return kp;
  }
  /** From a Solana CLI key file (a JSON array of 64 numbers). */
  static fromFile(path) {
    // Diagnostics never quote the file: a parse error message could contain secret bytes.
    const refuse = () => new Error(`${path}: not a readable Solana key file (expected a JSON array of 64 numbers)`);
    let parsed;
    try { parsed = JSON.parse(readFileSync(path, 'utf8')); } catch { throw refuse(); }
    if (!Array.isArray(parsed) || parsed.length !== 64 || !parsed.every(n => Number.isInteger(n) && n >= 0 && n <= 255)) throw refuse();
    try { return Keypair.fromSecretKey(Buffer.from(parsed)); } catch { throw new Error(`${path}: the public half of the key file does not match its seed`); }
  }
}

/** compact-u16 length prefix. */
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

/** Unique account metas in Solana's message order: payer, writable signers, readonly signers, writable, readonly. */
function orderedKeys(instructions, payer) {
  const keys = new Map();
  const touch = (pubkey, isSigner, isWritable, isProgram = false) => {
    const k = keys.get(pubkey) ?? {pubkey, isSigner: false, isWritable: false, isProgram: false};
    k.isSigner ||= isSigner;
    k.isWritable ||= isWritable;
    k.isProgram ||= isProgram;
    keys.set(pubkey, k);
  };
  touch(payer, true, true);
  for (const ix of instructions) {
    for (const a of ix.keys) touch(a.pubkey, a.isSigner, a.isWritable);
    touch(ix.programId, false, false, true);
  }
  return keys;
}

const groupOrder = k => (k.isSigner ? (k.isWritable ? 0 : 1) : (k.isWritable ? 2 : 3));
// The runtime accepts any order within a signer/writable group; this one keeps first use.
const sortKeys = (list, payer) => [list.find(k => k.pubkey === payer), ...list.filter(k => k.pubkey !== payer)
  .map((k, i) => ({k, i})).sort((a, b) => groupOrder(a.k) - groupOrder(b.k) || a.i - b.i).map(x => x.k)];

function compileInstructions(instructions, index) {
  const parts = [compactU16(instructions.length)];
  for (const ix of instructions) {
    const accounts = Buffer.from(ix.keys.map(a => index.get(a.pubkey)));
    const data = Buffer.from(ix.data);
    parts.push(Buffer.from([index.get(ix.programId)]), compactU16(accounts.length), accounts, compactU16(data.length), data);
  }
  return parts;
}

/** Legacy message bytes; returns `{message, signers}` (signer public keys in signature order). */
export function compileLegacy(instructions, payer, recentBlockhash) {
  const ordered = sortKeys([...orderedKeys(instructions, payer).values()], payer);
  const index = new Map(ordered.map((k, i) => [k.pubkey, i]));
  const signers = ordered.filter(k => k.isSigner);
  const header = Buffer.from([signers.length, signers.filter(k => !k.isWritable).length, ordered.filter(k => !k.isSigner && !k.isWritable).length]);
  const message = Buffer.concat([header, compactU16(ordered.length), ...ordered.map(k => keyBytes(k.pubkey)), keyBytes(recentBlockhash),
    ...compileInstructions(instructions, index)]);
  return {message, signers: signers.map(k => k.pubkey)};
}

/**
 * Version 0 message bytes. Every non-signer key that is not a program id and appears in one of `tables`
 * (`[{key, addresses}]`) is loaded from the first table holding it; everything else is static. Returns
 * `{message, signers, staticKeys, lookedUp}`.
 */
export function compileV0(instructions, payer, recentBlockhash, tables = []) {
  const all = [...orderedKeys(instructions, payer).values()];
  const lookups = tables.map(t => ({key: t.key, writable: [], readonly: [], wKeys: [], rKeys: []}));
  const statics = [];
  for (const k of all) {
    const t = k.isSigner || k.isProgram ? -1 : tables.findIndex(tb => tb.addresses.includes(k.pubkey));
    if (t < 0) { statics.push(k); continue; }
    const at = tables[t].addresses.indexOf(k.pubkey);
    if (k.isWritable) { lookups[t].writable.push(at); lookups[t].wKeys.push(k.pubkey); } else { lookups[t].readonly.push(at); lookups[t].rKeys.push(k.pubkey); }
  }
  const ordered = sortKeys(statics, payer);
  const loaded = [...lookups.flatMap(l => l.wKeys), ...lookups.flatMap(l => l.rKeys)];
  const index = new Map([...ordered.map(k => k.pubkey), ...loaded].map((key, i) => [key, i]));
  const signers = ordered.filter(k => k.isSigner);
  const header = Buffer.from([signers.length, signers.filter(k => !k.isWritable).length, ordered.filter(k => !k.isSigner && !k.isWritable).length]);
  const used = lookups.filter(l => l.writable.length + l.readonly.length > 0);
  const parts = [Buffer.from([0x80]), header, compactU16(ordered.length), ...ordered.map(k => keyBytes(k.pubkey)), keyBytes(recentBlockhash),
    ...compileInstructions(instructions, index), compactU16(used.length)];
  for (const l of used) parts.push(keyBytes(l.key), compactU16(l.writable.length), Buffer.from(l.writable), compactU16(l.readonly.length), Buffer.from(l.readonly));
  return {message: Buffer.concat(parts), signers: signers.map(k => k.pubkey), staticKeys: ordered.length, lookedUp: loaded.length};
}

/** Wire bytes: signatures in signer order, then the message. Fails above the 1,232-byte packet limit. */
export function signTransaction({message, signers}, keypairs) {
  const byKey = new Map(keypairs.map(k => [k.publicKey, k]));
  const signatures = signers.map(s => {
    const kp = byKey.get(s);
    if (!kp) throw new Error(`missing signer ${s}`);
    return kp.sign(message);
  });
  const wire = Buffer.concat([compactU16(signatures.length), ...signatures, message]);
  if (wire.length > 1232) throw new Error(`transaction is ${wire.length} bytes, above the 1,232-byte packet limit`);
  return {wire, signature: encodeBase58(signatures[0])};
}

/** The decoded addresses of an address lookup table account (56-byte header, then 32-byte keys). */
export function decodeLookupTable(data) {
  const out = [];
  for (let o = 56; o + 32 <= data.length; o += 32) out.push(encodeBase58(data.subarray(o, o + 32)));
  return out;
}

export class RpcError extends Error {
  constructor(method, error) { super(`${method}: ${error?.message ?? JSON.stringify(error)}`); this.rpc = error; }
}

/** A JSON-RPC connection. Read methods take a commitment (default `confirmed`). */
export class Connection {
  constructor(url, {commitment = 'confirmed', fetchImpl = fetch} = {}) {
    this.url = url;
    this.commitment = commitment;
    this.fetch = fetchImpl;
    this.id = 0;
  }
  async call(method, params = []) {
    const res = await this.fetch(this.url, {method: 'POST', headers: {'content-type': 'application/json'},
      body: JSON.stringify({jsonrpc: '2.0', id: ++this.id, method, params})});
    if (!res.ok) throw new RpcError(method, {message: `HTTP ${res.status}`});
    const body = await res.json();
    if (body.error) throw new RpcError(method, body.error);
    return body.result;
  }
  async getAccountInfo(key, commitment = this.commitment) {
    const r = await this.call('getAccountInfo', [key, {encoding: 'base64', commitment}]);
    return r.value && {...r.value, data: Buffer.from(r.value.data[0], 'base64')};
  }
  async getMultipleAccounts(keys, commitment = this.commitment) {
    const r = await this.call('getMultipleAccounts', [keys, {encoding: 'base64', commitment}]);
    return {context: r.context, value: r.value.map(v => v && {...v, data: Buffer.from(v.data[0], 'base64')})};
  }
  getLatestBlockhash(commitment = this.commitment) { return this.call('getLatestBlockhash', [{commitment}]).then(r => r.value); }
  getSlot(commitment = this.commitment) { return this.call('getSlot', [{commitment}]); }
  getBlockHeight(commitment = this.commitment) { return this.call('getBlockHeight', [{commitment}]); }
  getGenesisHash() { return this.call('getGenesisHash'); }
  getMinimumBalanceForRentExemption(size) { return this.call('getMinimumBalanceForRentExemption', [size]); }
  requestAirdrop(key, lamports) { return this.call('requestAirdrop', [key, lamports]); }
  getSignatureStatuses(signatures, {searchTransactionHistory = false} = {}) {
    return this.call('getSignatureStatuses', [signatures, {searchTransactionHistory}]).then(r => r.value);
  }
  /** Accounts owned by `program` matching `filters` (`dataSize`, `memcmp`); some public endpoints restrict this call. */
  async getProgramAccounts(program, filters = [], commitment = this.commitment) {
    const r = await this.call('getProgramAccounts', [program, {encoding: 'base64', commitment, filters}]);
    return r.map(a => ({pubkey: a.pubkey, account: {...a.account, data: Buffer.from(a.account.data[0], 'base64')}}));
  }
  getTransaction(signature, commitment = this.commitment) {
    return this.call('getTransaction', [signature, {commitment, encoding: 'json', maxSupportedTransactionVersion: 0}]);
  }
  sendRawTransaction(wire, {skipPreflight = false, preflightCommitment = this.commitment} = {}) {
    return this.call('sendTransaction', [wire.toString('base64'), {encoding: 'base64', skipPreflight, preflightCommitment}]);
  }
  /**
   * Simulates signed wire bytes; `addresses` returns those accounts' post-states (Buffer or null). With `preview` they
   * are only shown, so a success without them is still one.
   */
  async simulate(wire, {addresses, preview = false} = {}) {
    const cfg = {encoding: 'base64', commitment: this.commitment, sigVerify: false, replaceRecentBlockhash: false};
    if (addresses) cfg.accounts = {encoding: 'base64', addresses};
    const r = (await this.call('simulateTransaction', [wire.toString('base64'), cfg]))?.value;
    // Only an explicit `err: null` is a success, and a success has every account that was asked for.
    if (!r || !('err' in r) || (r.err === null && addresses && !preview && r.accounts?.length !== addresses.length)) {
      throw new RpcError('simulateTransaction', {message: 'incomplete answer'});
    }
    return {...r, accounts: r.accounts?.map(a => (a ? Buffer.from(a.data[0], 'base64') : null)) ?? null};
  }
  /** The `Custom(n)` code of a transaction error, the raw error otherwise, or null. */
  static customCode(err) { return err === null || err === undefined ? null : (err?.InstructionError?.[1]?.Custom ?? JSON.stringify(err)); }
}

const sleep = ms => new Promise(done => setTimeout(done, ms));

/** The outcome of a sent transaction could not be established; the signature identifies it. */
export class OutcomeUnknownError extends Error {
  constructor(signature, cause) {
    super(`outcome unknown, signature ${signature}: check it on an explorer before doing anything else; this client never re-signs`);
    this.signature = signature; this.outcomeUnknown = true; this.cause = cause;
  }
}

/** The blockhash expired and two history lookups at finalized found no trace of the transaction. */
export class ExpiredError extends Error {
  constructor(signature, height, lastValid) {
    super(`transaction ${signature} was not found after its blockhash expired (finalized block height ${height} > last valid ${lastValid}); `
      + 'check the signature on an explorer before sending again; this client never re-signs');
    this.signature = signature; this.expired = true;
  }
}

const FINAL = ['confirmed', 'finalized'];

/**
 * Compiles, signs, sends once and follows the signature. Only `confirmed` or `finalized` statuses decide the outcome
 * (a `processed` error may be on an abandoned fork). Expiry is declared only when the finalized block height is past
 * the blockhash's last valid height and two history-searching lookups, `recheckMs` apart, both find nothing. Any RPC
 * error after signing raises OutcomeUnknownError with the signature; the client never re-signs. Returns
 * `{signature, slot, computeUnits, wireBytes, staticKeys, lookedUp, details}`.
 */
export async function sendAndConfirm(conn, instructions, payer, signers, {tables = null, pollMs = 400, recheckMs = 3000} = {}) {
  const {blockhash, lastValidBlockHeight} = await conn.getLatestBlockhash();
  const compiled = tables ? compileV0(instructions, payer.publicKey, blockhash, tables) : compileLegacy(instructions, payer.publicKey, blockhash);
  const {wire, signature} = signTransaction(compiled, [payer, ...signers]);
  try {
    await conn.sendRawTransaction(wire);
  } catch (error) {
    // A preflight rejection (-32002) means the node refused the transaction before forwarding it.
    if (error?.rpc?.code === -32002) {
      const failed = new Error(`transaction ${signature} refused by preflight: ${error.message}`);
      failed.code = Connection.customCode(error.rpc?.data?.err);
      throw failed;
    }
    throw new OutcomeUnknownError(signature, error);
  }
  const decided = async st => {
    if (!st || !FINAL.includes(st.confirmationStatus)) return null;
    if (st.err) {
      const failed = new Error(`transaction ${signature} failed: ${JSON.stringify(st.err)}`);
      failed.code = Connection.customCode(st.err);
      failed.final = true;
      throw failed;
    }
    let tx = null;
    try { tx = await conn.getTransaction(signature); } catch { tx = null; }
    return {signature, slot: st.slot, computeUnits: tx?.meta?.computeUnitsConsumed ?? null, details: tx ? 'available' : 'details unavailable',
      wireBytes: wire.length, staticKeys: compiled.staticKeys ?? null, lookedUp: compiled.lookedUp ?? 0};
  };
  const read = async (history = false) => {
    try { return (await conn.getSignatureStatuses([signature], {searchTransactionHistory: history}))[0] ?? null; } catch (error) { throw new OutcomeUnknownError(signature, error); }
  };
  // Every status read, recent or from history, goes through `decided`: a confirmed or finalized status settles the
  // outcome at once, whichever lookup returned it.
  const decide = async st => {
    try { return await decided(st); } catch (error) { if (error.final || error.outcomeUnknown) throw error; throw new OutcomeUnknownError(signature, error); }
  };
  for (;;) {
    const done = await decide(await read());
    if (done) return done;
    let height;
    try { height = await conn.getBlockHeight('finalized'); } catch (error) { throw new OutcomeUnknownError(signature, error); }
    if (height > lastValidBlockHeight) {
      const first = await read(true);
      const fromFirst = await decide(first);
      if (fromFirst) return fromFirst;
      if (first === null) {
        await sleep(recheckMs);
        const second = await read(true);
        const fromSecond = await decide(second);
        if (fromSecond) return fromSecond;
        if (second === null) throw new ExpiredError(signature, height, lastValidBlockHeight);
      }
      // Seen somewhere: keep following it until a confirmed or finalized status decides.
    } else {
      // Rebroadcast of the identical signed bytes only; never a new signature.
      await conn.sendRawTransaction(wire, {skipPreflight: true}).catch(() => {});
    }
    await sleep(pollMs);
  }
}

/**
 * Simulates `instructions` without signing them: the wire carries all-zero placeholder signatures and the node is
 * asked not to verify signatures, so a dry run never hands a valid transaction to an RPC endpoint. Only the payer's
 * public key is used. Returns `{code, logs, accounts, unitsConsumed}` (code null on success; `unitsConsumed` are the
 * compute units the node reports, null when it reports none). No state changes.
 */
export async function simulate(conn, instructions, payer, _signers = [], {tables = null, addresses, preview} = {}) {
  const {blockhash} = await conn.getLatestBlockhash();
  const compiled = tables ? compileV0(instructions, payer.publicKey, blockhash, tables) : compileLegacy(instructions, payer.publicKey, blockhash);
  const wire = Buffer.concat([compactU16(compiled.signers.length), Buffer.alloc(64 * compiled.signers.length), compiled.message]);
  const r = await conn.simulate(wire, {addresses, preview});
  return {code: Connection.customCode(r.err), logs: r.logs ?? [], accounts: r.accounts, unitsConsumed: r.unitsConsumed ?? null};
}
