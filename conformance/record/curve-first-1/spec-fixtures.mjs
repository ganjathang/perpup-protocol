#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
/**
 * Writes the specification-derived fixtures of the curve-first-1 suite.
 *
 * Their expected results are computed here from the rules of docs/SPECIFICATION.md with BigInt arithmetic, never from
 * an executable: a program that disagrees with the specification fails them, where a fixture recorded from the
 * program would freeze the disagreement. Only the pre-state is borrowed: the account addresses, PDA bumps and layouts
 * come from recorded fixtures of the same suite (a template), and every number the rule talks about is replaced.
 *
 * Usage: node spec-fixtures.mjs [--check] [suite-dir]   (default conformance/fixtures/curve-first-1; run after record.sh)
 * `--check` writes nothing and exits 1 if a committed fixture differs from what the rules produce.
 */
import {existsSync, readFileSync, realpathSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const DEFAULT_SUITE_DIR = join(HERE, '..', '..', 'fixtures', 'curve-first-1');
let SUITE_DIR = DEFAULT_SUITE_DIR;
const outputs = new Map();

// Terms of docs/SPECIFICATION.md (section 2).
const TARGET = 500_000_000n;
const VIRTUAL_QUOTE = 9_500_000_000n;
const VIRTUAL_SHARES = 2_000_000_000_000n;
const FEE_BPS = 95n;
const BPS = 10_000n;
const BUDGET_DENOMINATOR = BPS + FEE_BPS; // 10,095: budget = amount * 10,000 / 10,095
const LAMPORTS_PER_SIGNATURE = 5_000n;
const REOPEN_DELAY_SECONDS = 600n;

// Curve account layout (docs/ACCOUNTS.md), SPL token account and mint layouts (SPL Token).
const CURVE = {phase: 8, reopened: 10, vquote: 112, vshares: 120, reserve: 128, frozenAt: 136};
const TOKEN_AMOUNT = 64;
const MINT_SUPPLY = 36;
const ceilDiv = (a, b) => (a + b - 1n) / b;

const load = name => JSON.parse(readFileSync(join(SUITE_DIR, `${name}.json`), 'utf8'));
const u64 = (data, off) => data.readBigUInt64LE(off);
const put64 = (data, off, v) => { if (v < 0n || v >= 1n << 64n) throw new Error(`u64 out of range: ${v}`); data.writeBigUInt64LE(v, off); };

/** Working copy of a template: decoded pre-state, a mutable post-state, and the transaction. */
function derive(baseName, name, description, rule, section) {
  const base = load(baseName);
  const pre = new Map(base.accounts.map(a => [a.address, {lamports: BigInt(a.lamports), owner: a.owner, executable: a.executable, data: Buffer.from(a.data, 'base64')}]));
  const post = new Map([...pre].map(([k, v]) => [k, {...v, data: Buffer.from(v.data)}]));
  const covered = [...base.expect.accounts.map(a => a.address), ...base.expect.unchanged];
  return {base, pre, post, covered, name, description, rule, section};
}

function finish(d, {status, error, tx, clock, ignore = {}}) {
  const fixture = {
    $spdx: ['SPDX-License-Identifier: Apache-2.0', 'SPDX-FileCopyrightText: 2026 The PerpUp Authors'],
    format: 'perpup-conformance/1',
    name: d.name,
    description: d.description,
    kind: 'specification',
    rule: d.rule,
    tags: [...new Set([...d.base.tags.filter(t => t !== 'refusal'), ...(status === 'failure' ? ['refusal'] : []), 'specification'])],
    source: {specification: `docs/SPECIFICATION.md ${d.section}`, preStateTemplate: d.base.name},
    runtime: clock ? {...d.base.runtime, clock: {...d.base.runtime.clock, ...clock}} : d.base.runtime,
    programs: d.base.programs,
    accounts: [...d.pre].map(([address, a]) => ({address, lamports: a.lamports.toString(), owner: a.owner, executable: a.executable, data: a.data.toString('base64')}))
      .sort((x, y) => x.address.localeCompare(y.address)),
    transaction: tx ?? d.base.transaction,
    expect: {status, ...(error ? {error} : {}), accounts: [], unchanged: []},
  };
  for (const address of [...d.covered].sort()) {
    const before = d.pre.get(address);
    const after = d.post.get(address);
    const same = before && after && before.lamports === after.lamports && before.owner === after.owner && before.data.equals(after.data);
    if (same) fixture.expect.unchanged.push(address);
    else fixture.expect.accounts.push({address, exists: true, lamports: after.lamports.toString(), owner: after.owner, executable: after.executable, data: after.data.toString('base64'), ...(ignore[address] ? {ignore: ignore[address]} : {})});
  }
  outputs.set(`${d.name}.json`, `${JSON.stringify(fixture, null, 2)}\n`);
}

const feePayerPays = (d, signatures) => { d.post.get(d.base.transaction.feePayer).lamports -= LAMPORTS_PER_SIGNATURE * BigInt(signatures); };

/** Buy accounts (docs/ACCOUNTS.md): 0 buyer, 1 curve, 2 share mint, 3 buyer shares, 4 quote mint, 5 escrow, 6 buyer quote, 7 treasury. */
function tradeAccounts(base) {
  const m = base.transaction.instructions[0].accounts.map(a => a.pubkey);
  return {buyer: m[0], curve: m[1], mint: m[2], buyerShares: m[3], escrow: m[5], buyerQuote: m[6], treasury: m[7]};
}

/** A curve that has already sold `reserve` atoms: consistent curve, share mint, escrow and holder balances. */
function seedCurve(d, acc, reserve, holderQuote) {
  const supply = reserve * VIRTUAL_SHARES / (VIRTUAL_QUOTE + reserve);
  const set = (addr, off, v) => put64(d.pre.get(addr).data, off, v);
  set(acc.curve, CURVE.vquote, VIRTUAL_QUOTE + reserve);
  set(acc.curve, CURVE.vshares, VIRTUAL_SHARES - supply);
  set(acc.curve, CURVE.reserve, reserve);
  set(acc.mint, MINT_SUPPLY, supply);
  set(acc.buyerShares, TOKEN_AMOUNT, supply);
  set(acc.escrow, TOKEN_AMOUNT, reserve);
  set(acc.buyerQuote, TOKEN_AMOUNT, holderQuote);
  for (const [k, v] of d.pre) d.post.set(k, {...v, data: Buffer.from(v.data)});
  return {supply, vquote: VIRTUAL_QUOTE + reserve, vshares: VIRTUAL_SHARES - supply};
}

const buyData = (amount, minimumShares) => {
  const b = Buffer.alloc(17);
  b[0] = 1;
  b.writeBigUInt64LE(amount, 1);
  b.writeBigUInt64LE(minimumShares, 9);
  return b.toString('base64');
};
const sellData = (shares, minimumQuote, flags = 0) => {
  const b = Buffer.alloc(18);
  b[0] = 3;
  b.writeBigUInt64LE(shares, 1);
  b.writeBigUInt64LE(minimumQuote, 9);
  b[17] = flags;
  return b.toString('base64');
};
const withData = (base, data) => ({...base.transaction, instructions: [{...base.transaction.instructions[0], data}]});

/** SPEC 2.2: what a Buy of `amount` does to the curve at (vquote, vshares, reserve). */
function specBuy({amount, vquote, vshares, reserve}) {
  const budget = amount * BPS / BUDGET_DENOMINATOR;
  const spend = budget < TARGET - reserve ? budget : TARGET - reserve;
  const fee = ceilDiv(spend * FEE_BPS, BPS);
  const shares = spend * vshares / (vquote + spend);
  return {spend, fee, shares};
}

/** SPEC 2.3: what a Sell of `shares` does at (vquote, vshares), outside the last-share rule. */
function specSell({shares, vquote, vshares}) {
  const output = shares * vquote / (vshares + shares);
  const fee = output === 0n ? 0n : (ceilDiv(output * FEE_BPS, BPS) < output - 1n ? ceilDiv(output * FEE_BPS, BPS) : output - 1n);
  return {output, fee, net: output - fee};
}

function applyBuy(d, acc, {spend, fee, shares}, frozenAt) {
  const g = (addr, off) => u64(d.post.get(addr).data, off);
  const s = (addr, off, v) => put64(d.post.get(addr).data, off, v);
  s(acc.curve, CURVE.vquote, g(acc.curve, CURVE.vquote) + spend);
  s(acc.curve, CURVE.vshares, g(acc.curve, CURVE.vshares) - shares);
  s(acc.curve, CURVE.reserve, g(acc.curve, CURVE.reserve) + spend);
  if (frozenAt !== undefined) { d.post.get(acc.curve).data[CURVE.phase] = 1; s(acc.curve, CURVE.frozenAt, frozenAt); }
  s(acc.mint, MINT_SUPPLY, g(acc.mint, MINT_SUPPLY) + shares);
  s(acc.buyerShares, TOKEN_AMOUNT, g(acc.buyerShares, TOKEN_AMOUNT) + shares);
  s(acc.buyerQuote, TOKEN_AMOUNT, g(acc.buyerQuote, TOKEN_AMOUNT) - spend - fee);
  s(acc.escrow, TOKEN_AMOUNT, g(acc.escrow, TOKEN_AMOUNT) + spend);
  s(acc.treasury, TOKEN_AMOUNT, g(acc.treasury, TOKEN_AMOUNT) + fee);
}

/** The specification-derived fixtures as file name -> text, built from the recorded templates in `suiteDir`. */
export function generate(suiteDir = DEFAULT_SUITE_DIR) {
  SUITE_DIR = suiteDir;
  outputs.clear();
  // 1. The purchase that reaches the target is capped at the remaining amount, rounds its fee up and freezes.
  {
    const d = derive('launch.buy.first-purchase', 'launch.buy.target-cap-and-fee-rounding-freezes',
      'The curve is 1,001 atoms short of the target and the buyer offers 10,000: the spend is capped at the remaining 1,001, the fee 9.5095 rounds up to 10, the reserve reaches the target and the curve freezes at the cluster time. Expected values computed from the specification.',
      'SPEC 2.2 Buy: spend = min(budget, target - reserve); fee = ceil(spend*95/10000); reaching the target freezes the curve with frozenAt = cluster unix time',
      '2.2');
    const acc = tradeAccounts(d.base);
    const reserve = TARGET - 1001n;
    const state = seedCurve(d, acc, reserve, 1_000_000_000n);
    const r = specBuy({amount: 10_000n, ...state, reserve});
    if (r.spend !== 1001n || r.fee !== 10n) throw new Error('boundary values moved');
    applyBuy(d, acc, r, BigInt(d.base.runtime.clock.unixTimestamp));
    feePayerPays(d, 2);
    finish(d, {status: 'success', tx: withData(d.base, buyData(10_000n, 1n))});
  }

  // 2 and 3. The minimum-shares boundary: exactly the shares the formula gives is accepted, one more is refused (903).
  for (const [suffix, refused] of [['accepted-at-exact-minimum', false], ['refused-one-above-minimum', true]]) {
    const d = derive('launch.buy.first-purchase', `launch.buy.minimum-shares-${suffix}`,
      refused
        ? 'A purchase of 100 USDC whose minimumShares is one above the shares the formula gives is refused with 903 and changes nothing. Expected values computed from the specification.'
        : 'A purchase of 100 USDC whose minimumShares equals exactly the shares the formula gives succeeds. Expected values computed from the specification.',
      'SPEC 2.2 Buy: shares = spend*vShares/(vQuote+spend), minted to the buyer; refused below minimumShares (903)',
      '2.2');
    const acc = tradeAccounts(d.base);
    const state = {vquote: VIRTUAL_QUOTE, vshares: VIRTUAL_SHARES, reserve: 0n};
    const r = specBuy({amount: 100_000_000n, ...state});
    if (refused) {
      feePayerPays(d, 2);
      finish(d, {status: 'failure', error: {scope: 'instruction', instructionIndex: 0, type: 'Custom', code: 903}, tx: withData(d.base, buyData(100_000_000n, r.shares + 1n))});
    } else {
      applyBuy(d, acc, r);
      feePayerPays(d, 2);
      finish(d, {status: 'success', tx: withData(d.base, buyData(100_000_000n, r.shares))});
    }
  }

  // 4. A sale whose output is one atom: the fee is min(ceil(output*95/10000), output - 1) = 0, so the seller gets the atom.
  {
    const d = derive('launch.sell.half-of-position', 'launch.sell.output-of-one-atom-pays-no-fee',
      'A sale whose output is exactly one atom pays no curve fee (the fee is capped at output - 1) and pays the atom to the seller. The curve state update mirrors Buy, which the specification states only for Buy. Expected values computed from the specification.',
      'SPEC 2.3 Sell: fee = min(ceil(output*95/10000), output - 1) when output > 0; net = output - fee to the seller',
      '2.3');
    const acc = tradeAccounts(d.base);
    const state = seedCurve(d, acc, 100_000_000n, 1_000_000_000n);
    let shares = 1n;
    while (specSell({shares, ...state}).output < 1n) shares += 1n;
    const r = specSell({shares, ...state});
    if (r.output !== 1n || r.fee !== 0n || r.net !== 1n) throw new Error('boundary values moved');
    const g = (addr, off) => u64(d.post.get(addr).data, off);
    const s = (addr, off, v) => put64(d.post.get(addr).data, off, v);
    s(acc.curve, CURVE.vquote, g(acc.curve, CURVE.vquote) - r.output);
    s(acc.curve, CURVE.vshares, g(acc.curve, CURVE.vshares) + shares);
    s(acc.curve, CURVE.reserve, g(acc.curve, CURVE.reserve) - r.output);
    s(acc.mint, MINT_SUPPLY, g(acc.mint, MINT_SUPPLY) - shares);
    s(acc.buyerShares, TOKEN_AMOUNT, g(acc.buyerShares, TOKEN_AMOUNT) - shares);
    s(acc.escrow, TOKEN_AMOUNT, g(acc.escrow, TOKEN_AMOUNT) - r.output);
    s(acc.buyerQuote, TOKEN_AMOUNT, g(acc.buyerQuote, TOKEN_AMOUNT) + r.net);
    s(acc.treasury, TOKEN_AMOUNT, g(acc.treasury, TOKEN_AMOUNT) + r.fee);
    feePayerPays(d, 2);
    finish(d, {status: 'success', tx: withData(d.base, sellData(shares, 1n))});
  }

  // 5. Reopen at exactly frozenAt + 600 s with an unrelated frozenAt (the recorded pair uses the harness clock).
  {
    const d = derive('launch.reopen.success-at-600-seconds', 'launch.reopen.allowed-at-exactly-frozen-at-plus-600',
      'A curve frozen at unix time 1,700,000,000 is reopened by a wallet that holds nothing at exactly 1,700,000,600: the phase becomes Open and the reopened flag is set; no other byte changes. Expected values computed from the specification.',
      'SPEC 2.5 Reopen: allowed once unix_timestamp >= frozenAt + 600; sets the phase to Open and the reopened flag; moves no funds',
      '2.5');
    const curve = d.base.transaction.instructions[0].accounts[0].pubkey;
    const frozenAt = 1_700_000_000n;
    put64(d.pre.get(curve).data, CURVE.frozenAt, frozenAt);
    if (d.pre.get(curve).data[CURVE.phase] !== 1) throw new Error('the template curve is not frozen');
    d.post.set(curve, {...d.pre.get(curve), data: Buffer.from(d.pre.get(curve).data)});
    const p = d.post.get(curve);
    p.data[CURVE.phase] = 0;
    p.data[CURVE.reopened] = 1;
    feePayerPays(d, 1);
    const unspecified = [{offset: CURVE.frozenAt, length: 8, reason: 'SPEC 2.5 does not say whether Reopen clears or keeps frozenAt'}];
    finish(d, {status: 'success', clock: {unixTimestamp: (frozenAt + REOPEN_DELAY_SECONDS).toString()}, ignore: {[curve]: unspecified}});
  }
  return new Map(outputs);
}

const IS_MAIN = (() => { try { return Boolean(process.argv[1]) && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
if (IS_MAIN) {
  const args = process.argv.slice(2);
  const check = args.includes('--check');
  const dir = args.find(a => !a.startsWith('--')) ?? DEFAULT_SUITE_DIR;
  const files = generate(dir);
  const stale = [];
  for (const [name, text] of files) {
    const path = join(dir, name);
    if (check) { if (!existsSync(path) || readFileSync(path, 'utf8') !== text) stale.push(name); } else writeFileSync(path, text);
  }
  if (check && stale.length > 0) { console.error(`spec-fixtures: out of date: ${stale.join(', ')}`); process.exit(1); }
  console.log(check ? `spec-fixtures: ${files.size} specification fixtures up to date` : `spec-fixtures: wrote ${files.size} fixtures into ${dir}`);
}
