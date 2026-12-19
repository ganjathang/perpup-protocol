#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Reference adapter: a pure JavaScript model of ONE instruction, Launch Reopen (op 5), that is not an sBPF
 * executable. It reads a fixture as JSON on standard input and prints an outcome as JSON on standard output, the
 * contract of conformance/ADAPTERS.md. Fixtures it does not model get `{"status":"unsupported"}`, which the runner
 * reports as skipped, never as passed.
 *
 * The model is written from docs/SPECIFICATION.md section 2.5 and the curve layout of docs/ACCOUNTS.md:
 *   - the curve account (account 0, owned by Launch, 288 bytes, magic "PUCURVE1") must be Frozen (phase 1), else
 *     badState (900);
 *   - Reopen is allowed once unix_timestamp >= frozenAt + 600, else tooEarly (909);
 *   - on success the phase becomes Open (0) and the reopened flag (byte 10) is set;
 *   - the transaction fee, 5,000 lamports per signature, is charged to the fee payer, also when Reopen fails (the
 *     runtime rule every adapter must apply, see ADAPTERS.md).
 * The one thing the specification leaves open is what happens to frozenAt; the model clears it because the recorded
 * fixtures show that the executable does (specification-derived fixtures leave those bytes unasserted).
 */
import {readFileSync, realpathSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

const LAMPORTS_PER_SIGNATURE = 5_000n;
const CURVE_SIZE = 288;
const MAGIC = Buffer.from('PUCURVE1', 'latin1');
const OFFSET = {magic: 0, phase: 8, reopened: 10, frozenAt: 136};
const REOPEN_OPCODE = 5;
const REOPEN_DELAY_SECONDS = 600n;
const BAD_STATE = 900;
const TOO_EARLY = 909;

const unsupported = reason => ({status: 'unsupported', reason});
const state = a => ({address: a.address, exists: true, lamports: a.lamports, owner: a.owner, executable: a.executable, data: a.data});

/** The outcome of `fixture` according to the model. */
export function model(fixture) {
  const tx = fixture.transaction;
  const launch = fixture.programs.find(p => p.role === 'launch');
  const [ix] = tx.instructions;
  if (!launch || tx.instructions.length !== 1 || ix.programId !== launch.address) return unsupported('not a single Launch instruction');
  const data = Buffer.from(ix.data, 'base64');
  if (data.length !== 1 || data[0] !== REOPEN_OPCODE) return unsupported('not Launch Reopen');
  if (ix.accounts.length !== 1 || !ix.accounts[0].isWritable) return unsupported('Reopen takes exactly one writable account');

  const feePayer = fixture.accounts.find(a => a.address === tx.feePayer);
  const paid = {...state(feePayer), lamports: (BigInt(feePayer.lamports) - LAMPORTS_PER_SIGNATURE * BigInt(tx.signers.length)).toString()};
  const refuse = code => ({status: 'failure', error: {scope: 'instruction', instructionIndex: 0, type: 'Custom', code}, accounts: [paid], logs: []});

  const curve = fixture.accounts.find(a => a.address === ix.accounts[0].pubkey);
  const bytes = curve ? Buffer.from(curve.data, 'base64') : null;
  if (!curve || curve.owner !== launch.address || bytes.length !== CURVE_SIZE || !bytes.subarray(OFFSET.magic, OFFSET.magic + 8).equals(MAGIC)) {
    return unsupported('account 0 is not a curve of this Launch');
  }
  if (bytes[OFFSET.phase] !== 1) return refuse(BAD_STATE);
  const now = BigInt(fixture.runtime.clock.unixTimestamp);
  if (now < bytes.readBigUInt64LE(OFFSET.frozenAt) + REOPEN_DELAY_SECONDS) return refuse(TOO_EARLY);
  const after = Buffer.from(bytes);
  after[OFFSET.phase] = 0;
  after[OFFSET.reopened] = 1;
  after.writeBigUInt64LE(0n, OFFSET.frozenAt);
  return {status: 'success', accounts: [{...state(curve), data: after.toString('base64')}, paid], logs: []};
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  process.stdout.write(`${JSON.stringify(model(JSON.parse(readFileSync(0, 'utf8'))))}\n`);
}
