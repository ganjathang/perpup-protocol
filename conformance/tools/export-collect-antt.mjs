#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {decodeBase58, findProgramAddress} from '../../client/lib/solana.mjs';
import {loadSuite, validateFixture} from '../../tools/conformance/format.mjs';

const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const SYSTEM = '1'.repeat(32);
const MAX_U64 = (1n << 64n) - 1n;
const ROLES = ['holder', 'curve', 'lot', 'settlement', 'release', 'recipient', 'quote'];
const keyBytes = (address) => decodeBase58(address, 32);
const key = (address) => BigInt('0x' + keyBytes(address).reverse().toString('hex')).toString();
const bytes = (a) => Buffer.from(a.data, 'base64');
const list = (values) => values.length ? '[ ' + values.join(', ') + ' ]' : '[]';
const u64 = (buf, offset) => buf.readBigUInt64LE(offset);
const addressAt = (buf, offset, address) => buf.subarray(offset, offset + 32).equals(keyBytes(address));

function requireScope(condition, detail) {
  if (!condition) throw new Error('CollectLocked fixture is outside the pilot: ' + detail);
}

function fixtureInput(fixture) {
  const issues = validateFixture(fixture);
  if (issues.length) throw new Error(issues.join('; '));
  const {name, programs, transaction: tx, runtime: {clock, assumedPrograms}, expect} = fixture;
  const [ix] = tx.instructions;
  const slots = ix.accounts;
  const [holder, curve, lot, settlement, release, recipient, quote, token] = slots.map((a) => a.pubkey);
  requireScope(/^launch\.collect\.[a-z0-9-]+$/.test(name) && tx.version === 'legacy' &&
    tx.instructions.length === 1 && ix.data === 'Dg==' && slots.length === 8 &&
    programs.length === 1 && programs[0].role === 'launch' && programs[0].address === ix.programId &&
    tx.feePayer === holder && tx.signers.length === 1 && tx.signers[0] === holder &&
    token === TOKEN && assumedPrograms.some((p) => p.address === token) &&
    new Set(slots.map((a) => a.pubkey)).size === 8 &&
    slots.every((a, i) => a.isSigner === (i === 0) && a.isWritable === [2, 4, 5].includes(i)) &&
    !expect.logMarkers?.length && (expect.status === 'success' || expect.error.type === 'Custom'),
  'expected one CollectLocked with seven data accounts, the classic Token program, and one fee payer');

  const accounts = ROLES.map((_, i) => fixture.accounts.find((a) => a.address === slots[i].pubkey));
  requireScope(fixture.accounts.length === 7 &&
    accounts.every((a) => a && !a.executable && BigInt(a.lamports) > 0n), 'expected seven funded pre-state accounts');
  const [wallet, curveAccount, lotAccount, endAccount, escrow, destination, mint] = accounts;
  requireScope(wallet.owner === SYSTEM && wallet.data === '' && BigInt(wallet.lamports) > 5000n,
    'expected a funded System fee payer');
  const c = bytes(curveAccount);
  const l = bytes(lotAccount);
  const e = bytes(endAccount);
  requireScope([curveAccount, lotAccount, endAccount].every((a) => a.owner === ix.programId) &&
    c.length === 408 && l.length === 104 && e.length === 32 &&
    c.toString('ascii', 0, 8) === 'PUCURVE3' &&
    l.toString('ascii', 0, 8) === 'PULOT001' &&
    e.toString('ascii', 0, 8) === 'PULEND01' &&
    addressAt(l, 24, curve) && addressAt(c, 288, release), 'expected typed curve, lot, and settlement layouts');

  const pda = (tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], ix.programId);
  const curvePda = pda('curv', c.subarray(16, 48), c.subarray(12, 14));
  const lotPda = pda('lot_', keyBytes(curve), keyBytes(holder), l.subarray(16, 24), l.subarray(12, 16));
  const endPda = pda('lend', keyBytes(curve), l.subarray(16, 24));
  requireScope(curvePda.address === curve && curvePda.bump === c[9] &&
    lotPda.address === lot && lotPda.bump === l[8] && endPda.address === settlement &&
    pda('resc', keyBytes(curve)).address === release, 'expected canonical curve, lot, settlement, and release addresses');

  const requireToken = (account, authority, role) => {
    const d = bytes(account);
    requireScope(account.owner === TOKEN && d.length === 165 && d[108] === 1 &&
      addressAt(d, 0, quote) && addressAt(d, 32, authority) && d.readUInt32LE(109) === 0,
    'expected an initialized non-native classic Token ' + role);
    return d;
  };
  const sourceBytes = requireToken(escrow, curve, 'release escrow');
  const destBytes = requireToken(destination, holder, 'recipient');
  const mintBytes = bytes(mint);
  requireScope(mint.owner === TOKEN && mintBytes.length === 82 && mintBytes[44] === 6 && mintBytes[45] === 1,
    'expected an initialized six-decimal quote mint');
  requireScope([...expect.accounts.map((a) => a.address), ...expect.unchanged].every((a) =>
    accounts.some((b) => b.address === a)) && expect.accounts.every((a) => a.exists && !a.ignore?.length),
  'cannot project non-data accounts, erased accounts, or partially asserted records');

  return {name, clock, ix, slots, accounts, expect, holder, lotBytes: l, settlementBytes: e, sourceBytes, destBytes};
}

/** Independently project the fixture's committed accounting before exporting it.
 * The calculation splits the price into a whole per-share quotient and its
 * remainder; the fixture producer and the AnTT model use endpoint products. */
export function checkCollectProjection(fixture) {
  const input = fixtureInput(fixture);
  const {holder, lotBytes: l, settlementBytes: e, sourceBytes, destBytes, expect, accounts} = input;
  const a = u64(l, 88);
  const shares = u64(l, 96);
  const total = u64(e, 16);
  const quote = u64(e, 24);
  let error;
  let due = 0n;
  requireScope(a + shares <= MAX_U64 && total > 0n, 'expected representable intervals and a nonzero settled supply');
  if (!addressAt(l, 56, holder)) error = 901;
  else if (l[9] !== 0) error = 930;
  else if (u64(l, 16) !== u64(e, 8)) error = 929;
  else if (a + shares > total) error = 904;
  else {
    const remainder = quote % total;
    due = shares * (quote / total) + (a + shares) * remainder / total - a * remainder / total;
    requireScope(due <= u64(sourceBytes, 64) && u64(destBytes, 64) + due <= MAX_U64,
      'expected funded and representable token balance changes');
  }
  if (expect.status !== (error ? 'failure' : 'success') || expect.error?.code !== error) {
    throw new Error(fixture.name + ': projected result differs from the fixture');
  }
  const asserted = accounts.map((pre) => {
    const post = expect.accounts.find((a) => a.address === pre.address);
    return post ?? pre;
  });
  const expectedData = accounts.map(bytes);
  if (!error) {
    expectedData[2][9] = 1;
    expectedData[4].writeBigUInt64LE(u64(sourceBytes, 64) - due, 64);
    expectedData[5].writeBigUInt64LE(u64(destBytes, 64) + due, 64);
  }
  for (const [i, post] of asserted.entries()) {
    const pre = accounts[i];
    const expectedLamports = i === 0 ? BigInt(pre.lamports) - 5000n : BigInt(pre.lamports);
    if (!expectedData[i].equals(bytes(post)) || BigInt(post.lamports) !== expectedLamports ||
        post.owner !== pre.owner || post.executable !== pre.executable) {
      throw new Error(fixture.name + ': projected ' + ROLES[i] + ' record differs from the fixture');
    }
  }
  return {...input, asserted, error, due};
}

function accountLiteral(record) {
  const data = bytes(record);
  const lines = [];
  for (let i = 0; i < data.length; i += 24) lines.push([...data.subarray(i, i + 24)].join(', '));
  const literal = lines.length ? '[ ' + lines.join(',\n    ') + ' ]' : '[]';
  return 'record { lamports = ' + record.lamports + '; owner = ' + key(record.owner) +
    '; executable = ' + record.executable + '; bytes = ' + literal + ' }';
}

const HEADER = `-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
-- Generated by conformance/tools/export-collect-antt.mjs from the CollectLocked JSON vectors.
-- Checker evidence and scope: see conformance/antt/README.md.
from Prim.Native.Nat use suc, zero, ℕ, ◌<◌
from native.Bool use eqb
from std.Bool use cond, false, true
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌
from svm.Account use Account, Db, Ix, Res, empty, err, outcome, upd
from perpup.CollectModel use collect, succeeded
from perpup.ReopenModel use chargeFee

unfolding K = (chargeFee, collect, succeeded, perpup.CollectModel.allocation, perpup.CollectModel.pay,
  perpup.CollectModel.payoutIx, perpup.CollectModel.finishPayout, perpup.CollectModel.markCollected,
  svm.Account.outcome, svm.Account.commit, svm.Account.reap, svm.Account.mem, svm.Account.upd,
  svm.Account.key, svm.Account.fld, svm.Account.put, svm.Account.setData, svm.Account.isSigner,
  svm.Account.isWritable, svm.Account.nAccs, svm.Account.ixLen, svm.Account.guard,
  svm.Bytes.rd, svm.Bytes.wr, svm.Bytes.byte, svm.Spl.amount, svm.Spl.transferChecked,
  svm.Spl.tcChecks, svm.Spl.tcEffects, svm.Contract.step, svm.Contract.apply, svm.Contract.apply1)
`;

export function exportCollectSuite(fixtures) {
  if (!fixtures.length) throw new Error('No CollectLocked fixtures');
  const cases = fixtures.map(checkCollectProjection).sort((a, b) => a.name < b.name ? -1 : a.name === b.name ? 0 : 1);
  if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('Duplicate CollectLocked fixture name');

  const records = new Map();
  function intern(a) {
    const shape = accountLiteral(a);
    if (!records.has(shape)) records.set(shape, 'account-' + records.size);
    return records.get(shape);
  }

  const modules = cases.map(({name, clock, ix, holder, slots, accounts, asserted, error}) => {
    const prefix = 'case-' + name.split('.').at(-1);
    const pre = accounts.map(intern);
    const post = asserted.map(intern);
    const labels = slots.map((a) => key(a.pubkey));
    const database = accounts.reduceRight((expr, a, i) =>
      'upd (' + expr + ') ' + key(a.address) + ' ' + pre[i], 'λ k. empty');
    const assertions = ROLES.map((role, i) => {
      const field = prefix + '-' + role;
      return 'pub ' + field + ' : ' + prefix + '-post ' + labels[i] + ' ≡ ' + post[i] +
        '\nunfolding K\n' + field + ' = refl';
    });
    const status = error ? prefix + '-result ≡ err ' + error : 'succeeded ' + prefix + '-result ≡ true';
    return `
-- ${name}.json
abbrev pub ${prefix}-pre : Db
${prefix}-pre = ${database}

abbrev pub ${prefix}-ix : Ix
${prefix}-ix = record { prog = ${key(ix.programId)}; accs = ${list(labels)};
  signers = ${list([key(holder)])}; writable = ${list(labels.filter((_, i) => [0, 2, 4, 5].includes(i)))};
  ixd = [ 14 ]; slot = ${clock.slot}; slot_ok = omega }

abbrev pub ${prefix}-charged : Db
${prefix}-charged = chargeFee ${prefix}-pre ${key(holder)}

abbrev pub ${prefix}-result : Res Db
${prefix}-result = collect ${prefix}-ix ${prefix}-charged

abbrev pub ${prefix}-post : Db
${prefix}-post = outcome ${prefix}-charged ${prefix}-ix.writable ${prefix}-result

pub ${prefix}-status : ${status}
unfolding K
${prefix}-status = refl

${assertions.join('\n\n')}
`;
  });
  const definitions = Array.from(records, ([value, label]) => 'abbrev pub ' + label + ' : Account\n' + label + ' = ' + value);
  return HEADER + '\n' + definitions.join('\n\n') + '\n' + modules.join('\n');
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [dir, output] = process.argv.slice(2);
  if (!dir || process.argv.length > 4) {
    console.error('Usage: node conformance/tools/export-collect-antt.mjs COLLECT_SUITE_DIRECTORY [OUT_ANTT]');
    process.exitCode = 2;
  } else {
    const {fixtures, problems} = loadSuite(dir);
    if (problems.length) throw new Error(problems.join('\n'));
    const text = exportCollectSuite(fixtures.map(({fixture}) => fixture));
    if (output) writeFileSync(output, text);
    else process.stdout.write(text);
  }
}
