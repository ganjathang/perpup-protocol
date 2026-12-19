// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {cpSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {after, describe, it} from 'node:test';
import {fileURLToPath} from 'node:url';
import {checkReleaseInput, checkReleaseManifest, checkSpec, collectLocked, isKey32, lockInto, newLockClass, poolDeposit, poolRedeem, settleLocked, deriveMarketTerms, mulDiv, openingQuotes, tilingErrors, typeSize, viewErrors} from './check-spec.mjs';
import {DEFAULT_DIR, DOCUMENTS, loadSpec, renderInto, SECTIONS, staleSections, usdc} from './render-spec.mjs';

const ROOT = fileURLToPath(new URL('../../', import.meta.url));
const DIR = join(ROOT, DEFAULT_DIR);
const SCRATCH = mkdtempSync(join(realpathSync(tmpdir()), 'perpup-spec-'));
after(() => rmSync(SCRATCH, {recursive: true, force: true}));

let copies = 0;
/** A private copy with altered JSON and, by default, both generated documents refreshed. */
function mutated(file, mutate, options) {
  return mutatedSpec({[file]: mutate}, options);
}
function mutatedSpec(mutations, {rerender = true} = {}) {
  const dir = join(SCRATCH, `copy-${copies += 1}`);
  cpSync(DIR, dir, {recursive: true});
  for (const [file, mutate] of Object.entries(mutations)) {
    const path = join(dir, 'spec', `${file}.json`);
    const value = JSON.parse(readFileSync(path, 'utf8'));
    mutate(value);
    writeFileSync(path, JSON.stringify(value, null, 2));
  }
  if (rerender) {
    try { for (const [document, names] of Object.entries(DOCUMENTS)) writeFileSync(join(dir, document), renderInto(readFileSync(join(dir, document), 'utf8'), loadSpec(dir), names)); } catch { /* the mutation broke rendering; the check reports it */ }
  }
  return checkSpec(dir).errors;
}
const has = (errors, pattern) => assert.ok(errors.some(e => pattern.test(e)), `expected an error matching ${pattern}, got:\n${errors.join('\n')}`);

describe('the committed Generation 1 specification', () => {
  it('is consistent', () => {
    const {errors, summary} = checkSpec(DIR);
    assert.deepEqual(errors, []);
    assert.equal(summary.generation, 'g0001');
    assert.ok(summary.tiers >= 6 && summary.instructions >= 16 && summary.guarantees >= 30);
  });

  it('has up-to-date generated sections in SPEC.md, and rendering is idempotent', () => {
    const spec = loadSpec(DIR);
    const text = readFileSync(join(DIR, 'SPEC.md'), 'utf8');
    assert.deepEqual(staleSections(text, spec), []);
    assert.equal(renderInto(text, spec), text);
    assert.equal(Object.keys(SECTIONS).length, 10);
  });

  it('renders amounts exactly: the depth for full capacity is enough and one atom less is not', () => {
    assert.equal(usdc('3333333334'), '3,333.333334');
    assert.equal(usdc('80000000'), '80');
    const {terms} = loadSpec(DIR);
    const k = Object.fromEntries(terms.constants.map(c => [c.id, BigInt(c.value)]));
    const text = readFileSync(join(DIR, 'SPEC.md'), 'utf8');
    for (const t of terms.tiers) {
      const T = BigInt(t.target);
      const depth = BigInt(t.derived.depthForFullCapacity);
      assert.equal(deriveMarketTerms(k, T, depth, k.GRADUATE_MIN_PRICE).riskBase, T);
      assert.ok(deriveMarketTerms(k, T, depth - 1n, k.GRADUATE_MIN_PRICE).riskBase < T, `tier ${t.id}: one atom less depth must not give full capacity`);
      assert.ok(text.includes(`| ${usdc(depth)} |`), `tier ${t.id}: SPEC.md shows the exact depth`);
    }
  });

  it('single and split purchases: at most 200 x target shares, one atom less per extra purchase at most', () => {
    const {terms} = loadSpec(DIR);
    for (const t of terms.tiers) {
      const T = BigInt(t.target);
      const buy = (state, spend) => { const shares = mulDiv(spend, state.vs, state.vq + spend); return {vq: state.vq + spend, vs: state.vs - shares, minted: state.minted + shares}; };
      const fresh = {vq: 19n * T, vs: 4000n * T, minted: 0n};
      const single = buy(fresh, T);
      assert.equal(single.minted, 200n * T);
      assert.equal(single.vq * 3800n, single.vs * 20n, 'after one purchase of the target the price is (20/19)^2 times the first');
      const split = buy(buy(fresh, 1n), T - 1n);
      assert.ok(split.minted <= 200n * T && split.minted >= 200n * T - 2n);
    }
  });

  it('gives every tier the price path of the previous generation and the stated capacity', () => {
    const {terms} = loadSpec(DIR);
    const k = Object.fromEntries(terms.constants.map(c => [c.id, BigInt(c.value)]));
    assert.deepEqual(terms.tiers.map(t => t.targetUsdc), [500, 10000, 25000, 100000, 500000, 1000000]);
    for (const t of terms.tiers) {
      const T = BigInt(t.target);
      assert.equal(BigInt(t.derived.virtualQuote), 19n * T);
      assert.equal(BigInt(t.derived.virtualShares), 4000n * T);
      assert.equal(BigInt(t.derived.bufferSeed) * 10000n, T * 80n, 'the seed is exactly 0.8 % for every tier');
      const full = deriveMarketTerms(k, T, BigInt(t.derived.depthForFullCapacity), k.GRADUATE_MIN_PRICE);
      assert.equal(full.riskBase, T);
      const thin = deriveMarketTerms(k, T, BigInt(t.derived.depthForFullCapacity) / 10n, k.GRADUATE_MIN_PRICE);
      assert.ok(thin.notional.inventory * 100n <= BigInt(t.derived.depthForFullCapacity) / 10n, 'inventory cap within 1 % of the depth');
      assert.ok(thin.notional.inventory < full.notional.inventory);
    }
    assert.equal(terms.tiers.find(t => t.name === 'test').clusters.join(), 'devnet');
  });
});

describe('arithmetic helpers', () => {
  it('mulDiv floors, ceils and refuses what lean-svm refuses', () => {
    assert.equal(mulDiv(7n, 3n, 2n), 10n);
    assert.equal(mulDiv(7n, 3n, 2n, true), 11n);
    assert.equal(mulDiv((1n << 64n) - 1n, (1n << 64n) - 1n, (1n << 64n) - 1n), (1n << 64n) - 1n);
    assert.throws(() => mulDiv(1n, 1n, 0n), /division by zero/);
    assert.throws(() => mulDiv(1n << 63n, 4n, 1n), /quotient exceeds u64/);
  });

  it('deriveMarketTerms refuses a zero cap and never clamps', () => {
    const {terms} = loadSpec(DIR);
    const k = Object.fromEntries(terms.constants.map(c => [c.id, BigInt(c.value)]));
    assert.equal(deriveMarketTerms(k, 10n ** 10n, 0n, 10n ** 7n).ok, false, 'no depth, no market');
    const m = deriveMarketTerms(k, 10n ** 10n, 10n ** 12n, 10n ** 7n);
    assert.deepEqual([m.notional.inventory, m.notional.oi, m.notional.fill], [666_666_666n, 888_888_888n, 111_111_111n]);
    assert.deepEqual([m.quantity.inventory, m.quantity.oi, m.quantity.fill], [66_666_666n, 88_888_888n, 11_111_111n]);
    assert.equal(m.ok, true);
    // A price far below the window would need more than upstream MAX_OI: refused, not clamped.
    assert.equal(deriveMarketTerms(k, 10n ** 12n, 10n ** 17n, 1n).ok, false);
  });

  it('openingQuotes reproduces the band rule at the price floor', () => {
    const {terms} = loadSpec(DIR);
    const k = Object.fromEntries(terms.constants.map(c => [c.id, BigInt(c.value)]));
    // The worst opening edge follows from the compiled terms: base spread, skew, impact, both surcharge caps and the trading fee.
    const worstEdge = k.MATCHER_BASE_SPREAD_BPS + k.MATCHER_MAX_SKEW_BPS + k.MATCHER_IMPACT_BPS + k.MATCHER_QUAD_IMPACT_BPS + 2n * k.MATCHER_TOXIC_FLOW_MAX_BPS + k.MATCHER_BASIS_SURCHARGE_BPS + k.MARKET_TRADE_FEE_BPS;
    assert.equal(worstEdge, 153n);
    const q = openingQuotes(k, 10_000n, 500n, worstEdge);
    assert.deepEqual([q.markHi, q.markLo], [11_667n, 8_333n]);
    assert.ok(q.askOk && q.bidOk);
    assert.equal(openingQuotes(k, 10_000n, 500n, 700n).askOk, false, 'an edge of 7 % no longer fits');
    assert.equal(openingQuotes(k, 5n, 0n, worstEdge).askOk, false, 'the low-price case of the previous generation');
  });

  it('layout helpers find gaps, overlaps and size mismatches', () => {
    assert.equal(typeSize('bytes[24]'), 24);
    assert.equal(typeSize('pubkey'), 32);
    const f = (name, offset, type) => ({name, offset, size: typeSize(type), type});
    assert.deepEqual(tilingErrors([f('a', 0, 'u64'), f('b', 8, 'pubkey')], 40, 'x'), []);
    assert.match(tilingErrors([f('a', 0, 'u64'), f('b', 4, 'u64')], 12, 'x').join(), /overlaps/);
    assert.match(tilingErrors([f('a', 0, 'u64'), f('b', 16, 'u64')], 24, 'x').join(), /gap/);
    assert.match(tilingErrors([f('a', 0, 'u64')], 16, 'x').join(), /fields end at 8, size is 16/);
    assert.match(viewErrors([f('a', 0, 'u64'), f('b', 4, 'u8')], 16, 'v').join(), /overlaps/);
    assert.match(viewErrors([f('a', 12, 'u64')], 16, 'v').join(), /beyond size/);
  });
});

describe('the pool model: pro-rata redemption and deposits', () => {
  const U64 = (1n << 64n) - 1n;
  const split = (state, parts) => { let st = state, lock = 0n, pay = 0n; for (const p of parts) { const r = poolRedeem(st, p); lock += r.lock; pay += r.pay; st = r.next; } return {lock, pay, state: st}; };
  // The two states in which an earlier formula (class values floored in quote atoms) locked 199 and 67 share atoms more when split.
  const cases = [
    [{A: 100_000_000_000n, L: 0n, E: 500_000_000n, F: 499_990_000n, I: 10_000n}, [49_999_990_000n, 50_000_010_000n]],
    [{A: 120_000_000_000n, L: 0n, E: 600_000_000n, F: 599_990_000n, I: 10_000n}, [40_000_000_000n, 40_000_000_000n]],
  ];
  // G-021. All comparisons are exact: p = E / T is never rounded, inequalities are cross-multiplied by T.
  // (2) one order split into k calls: lock_split <= lock_whole + k; pay_split >= pay_whole - k x (1 + p);
  //     pay_split - pay_whole < 1 + p; pay_split <= Q of the first state.
  // (3) two equal successive holders: payments differ by less than 2 x (1 + p); locks by less than 2 + 1 / p share atoms.
  const six = {A: 6n, L: 0n, E: 149_999n, F: 139_999n, I: 10_000n};
  const burned = {A: 20_000n, L: 0n, E: 500_000_000n, F: 499_990_000n, I: 10_000n};
  it('splitting one order: the bounds of G-021 (2), with the reviewers\' counterexamples to earlier wordings', () => {
    const more = [...cases, [burned, [2n, 2n]], [{A: 100_000_000_000n, L: 0n, E: 500_000_000n, F: 499_990_000n, I: 10_000n}, [99_999_000_000n, 1_000_000n]], [six, [3n, 3n]], [six, [1n, 1n]]];
    for (const [state, parts] of more) {
      const whole = poolRedeem(state, parts.reduce((a, b) => a + b));
      const pieces = split(state, parts);
      const k = BigInt(parts.length), T = state.A + state.L, E = state.E;
      assert.ok(pieces.lock <= whole.lock + k, `lock ${pieces.lock} against ${whole.lock}`);
      assert.ok((whole.pay - pieces.pay) * T <= k * (T + E), `pay ${pieces.pay} against ${whole.pay}`);
      assert.ok((pieces.pay - whole.pay) * T < T + E, `a split pays less than 1 + p more: ${pieces.pay} against ${whole.pay}`);
      assert.ok(pieces.pay <= whole.Q);
    }
    assert.deepEqual([poolRedeem(burned, 4n).lock, poolRedeem(burned, 4n).pay, split(burned, [2n, 2n]).lock, split(burned, [2n, 2n]).pay], [1n, 75_000n, 2n, 50_000n]);
    const [big, parts] = more[3];
    assert.deepEqual([poolRedeem(big, big.A).lock, split(big, parts).lock, poolRedeem(big, big.A).pay, split(big, parts).pay], [10_000_000n, 9_999_910n, 499_950_000n, 499_949_999n]);
    // A split can also pay more than the whole order: six shares at once lock 3 and pay 74,999; three and three lock 2 and pay 99,999.
    assert.deepEqual([poolRedeem(six, 6n).lock, poolRedeem(six, 6n).pay, split(six, [3n, 3n]).lock, split(six, [3n, 3n]).pay], [3n, 74_999n, 2n, 99_999n]);
    assert.deepEqual([split(six, [1n, 1n]).pay, poolRedeem(six, 2n).pay], [0n, 24_999n]);
  });
  it('two equal successive holders: the bounds of G-021 (3)', () => {
    const pairs = [[six, 3n], [{A: 30_000_000n, L: 0n, E: 149_999n, F: 139_999n, I: 10_000n}, 15_000_000n], [{A: 20_000_000n, L: 0n, E: 100_001n, F: 90_001n, I: 10_000n}, 10_000_000n], [{A: 100_000_000_000n, L: 0n, E: 500_000_000n, F: 499_990_000n, I: 10_000n}, 50_000_000_000n]];
    const seen = [];
    for (const [state, each] of pairs) {
      const first = poolRedeem(state, each), second = poolRedeem(first.next, each);
      const T = state.A + state.L, E = state.E;
      const dPay = second.pay > first.pay ? second.pay - first.pay : first.pay - second.pay;
      const dLock = second.lock > first.lock ? second.lock - first.lock : first.lock - second.lock;
      assert.ok(dPay * T < 2n * (T + E), `payments ${first.pay} and ${second.pay}`);
      assert.ok(dLock * E < 2n * E + T, `locks ${first.lock} and ${second.lock}`);
      seen.push([first.pay, first.lock, second.pay, second.lock]);
    }
    // Expensive share atoms: the first of two equal holders carries the whole reserve. Cheap ones: the locks differ by 51 and 67 share atoms.
    assert.deepEqual(seen[0], [24_999n, 2n, 75_000n, 0n]);
    assert.deepEqual([seen[1][1] - seen[1][3], seen[2][1] - seen[2][3]], [51n, 67n]);
  });
  // SPEC 10.5, G-024: one settlement per lock epoch, lots paid by the interval rule.
  const collectAll = (cls, lots, order) => { let c = cls, paid = 0n; const each = []; for (const i of order) { const r = collectLocked(c, lots[i]); assert.ok(r, 'a lot of a settled epoch collects'); c = r.cls; paid += r.due; each[i] = r.due; } return {cls: c, paid, each}; };
  it('exhaustive over small states: closing all lots empties the funding of the epoch exactly, in every order', () => {
    const compositions = n => (n === 0n ? [[]] : Array.from({length: Number(n)}, (_, k) => BigInt(k + 1)).flatMap(first => compositions(n - first).map(rest => [first, ...rest])));
    const permutations = xs => (xs.length <= 1 ? [xs] : xs.flatMap((x, i) => permutations([...xs.slice(0, i), ...xs.slice(i + 1)]).map(p => [x, ...p])));
    let checked = 0;
    for (let U = 1n; U <= 7n; U += 1n) for (const parts of compositions(U)) for (let P = 0n; P <= 9n; P += 1n) {
      let start = 0n;
      const lots = parts.map(shares => { const lot = {epoch: 0n, start, shares, collected: false}; start += shares; return lot; });
      const cls = {epoch: 1n, escrow: P, settled: new Map([[0n, {shares: U, quote: P}]])};
      const orders = permutations(parts.map((_, i) => i));
      let first = null;
      for (const order of orders) {
        const r = collectAll(cls, lots, order);
        assert.equal(r.paid, P); assert.equal(r.cls.escrow, 0n);
        if (first) assert.deepEqual(r.each, first); else first = r.each;
        for (const [i, lot] of lots.entries()) {
          const error = r.each[i] * U - P * lot.shares;
          assert.ok(-U < error && error < U, 'within one atom of the exact part');
        }
        checked += 1;
      }
    }
    assert.equal(checked, 136990);
  });
  it('a journey: two holders lock, the position closes, one settlement, exact payment; the cases that broke the index design', () => {
    let pool = {A: 100_000_000_000n, L: 0n, E: 500_000_000n, F: 499_980_000n, I: 20_000n};
    let cls = newLockClass();
    const r1 = poolRedeem(pool, 60_000_000_000n); const lot1 = lockInto(pool, cls, r1.lock); pool = r1.next;
    const r2 = poolRedeem(pool, 40_000_000_000n); const lot2 = lockInto(pool, cls, r2.lock); pool = r2.next;
    assert.deepEqual([lot1.start, lot2.start, pool.L], [0n, r1.lock, r1.lock + r2.lock]);
    assert.equal(settleLocked(pool, cls), null, 'not while the pool holds a position');
    assert.equal(settleLocked({...pool, I: 10_000n, F: pool.E - 10_000n}, cls), null, 'nor after a partial close: there is no partial release');
    const flat = {...pool, I: 0n, F: pool.E};
    assert.equal(settleLocked(flat, cls, 1n), null, 'nor while any profit is pending');
    const end = settleLocked(flat, cls); cls = end.cls;
    assert.deepEqual([end.next.L, cls.epoch, cls.escrow], [0n, 1n, end.pay]);
    assert.equal(collectLocked(cls, {...lot1, epoch: 1n}), null, 'an unsettled epoch pays nothing');
    const paid = collectAll(cls, [lot1, lot2], [1, 0]);
    assert.equal(paid.paid, end.pay); assert.equal(paid.cls.escrow, 0n);
    assert.equal(collectLocked(paid.cls, {...lot1, collected: true}), null);
    // A lock split into two adjacent lots is paid exactly what one lot is paid (the index design shifted ownership to incumbents).
    const one = collectLocked({epoch: 1n, escrow: 225_000n, settled: new Map([[0n, {shares: 3n, quote: 225_000n}]])}, {epoch: 0n, start: 2n, shares: 1n, collected: false});
    assert.equal(one.due, 75_000n, 'one of three locked shares is paid a third, not a quarter');
    const U = 30_000_000n, P = 150_000n, cls3 = {epoch: 1n, escrow: P, settled: new Map([[0n, {shares: U, quote: P}]])};
    const whole = collectLocked(cls3, {epoch: 0n, start: 10_000_000n, shares: 20_000_000n, collected: false}).due;
    const halves = collectAll(cls3, [{epoch: 0n, start: 10_000_000n, shares: 7n, collected: false}, {epoch: 0n, start: 10_000_007n, shares: 19_999_993n, collected: false}], [0, 1]).paid;
    assert.equal(whole, halves);
    // Three former partial releases are one settlement now: 150,000 withdrawn, 50,000 and 100,000 paid, nothing stranded.
    const both = collectAll(cls3, [{epoch: 0n, start: 0n, shares: 10_000_000n, collected: false}, {epoch: 0n, start: 10_000_000n, shares: 20_000_000n, collected: false}], [0, 1]);
    assert.deepEqual([both.each, both.cls.escrow], [[50_000n, 100_000n], 0n]);
    // Where a lot lies decides who gets a rounding atom (the bound is per lot): the reviewers' two examples.
    const pays = (U, P, intervals) => intervals.map(([start, shares]) => collectLocked({epoch: 1n, escrow: P, settled: new Map([[0n, {shares: U, quote: P}]])}, {epoch: 0n, start, shares, collected: false}).due);
    assert.deepEqual(pays(3n, 50_002n, [[0n, 2n], [2n, 1n]]), [33_334n, 16_668n]);
    assert.deepEqual(pays(3n, 50_002n, [[0n, 1n], [1n, 1n], [2n, 1n]]), [16_667n, 16_667n, 16_668n]);
    assert.deepEqual(pays(4n, 2n, [[0n, 1n], [1n, 1n], [2n, 1n], [3n, 1n]]), [0n, 1n, 0n, 1n]);
    // A second epoch: locks after the settlement start at 0 again and do not touch the first epoch's funding.
    const later = lockInto({...end.next, L: 0n}, cls, 5n);
    assert.deepEqual([later.epoch, later.start], [1n, 0n]);
    assert.equal(lockInto({...end.next, L: 0n}, {...cls, epoch: (1n << 64n) - 1n}, 5n), null, 'the last epoch number takes no lock');
  });
  // Arithmetic only. Account creation, PDA identity, signer checks and rollback require VM fixtures.
  it('collects across two settled epochs in reverse and mixed order, including a zero payout', () => {
    const pool = {A: 0n, L: 3n, E: 2n, F: 2n, I: 0n};
    const first = settleLocked(pool, newLockClass());
    const second = settleLocked({...pool, E: 6n, F: 6n}, first.cls);
    let cls = second.cls;
    assert.equal(cls.escrow, 8n);
    for (const [epoch, start, shares, due] of [
      [1n, 0n, 1n, 2n], [0n, 0n, 1n, 0n], [1n, 1n, 2n, 4n], [0n, 1n, 2n, 2n],
    ]) {
      const result = collectLocked(cls, {epoch, start, shares, collected: false});
      assert.equal(result.due, due);
      assert.equal(collectLocked(result.cls, result.lot), null);
      cls = result.cls;
    }
    assert.equal(cls.escrow, 0n);
  });
  it('settles the final usable epoch and collects a full-width payout', () => {
    const cls = {...newLockClass(), epoch: U64 - 1n};
    const pool = {A: 0n, L: U64, E: U64, F: U64, I: 0n};
    const result = settleLocked(pool, cls);
    assert.equal(result.cls.epoch, U64);
    assert.equal(lockInto(result.next, result.cls, 1n), null);
    const lot = {epoch: cls.epoch, start: 0n, shares: U64, collected: false};
    assert.equal(collectLocked(result.cls, lot).due, U64);
  });
  it('holds at the full width of 64-bit equity', () => {
    const wide = {A: U64 - 5n, L: 5n, E: U64, F: U64 - 10_000n, I: 10_000n};
    const r = poolRedeem(wide, wide.A);
    assert.ok(r.pay <= r.Q && r.lock <= wide.A && r.next.E >= 5n * wide.I);
    assert.equal(poolDeposit(wide, 1n), null);
  });
  it('never pays out of the reserve, and everyone redeeming leaves the reserve locked', () => {
    for (const [state] of cases) {
      const all = poolRedeem(state, state.A);
      assert.ok(all.pay <= all.Q);
      assert.ok(all.next.E >= 5n * state.I);
      assert.equal(all.next.A, 0n);
      assert.ok(all.next.L * all.next.E / (all.next.A + all.next.L) >= all.reserve - 1n);
    }
    const under = {A: 1n, L: 1n, E: 49_999n, F: 39_999n, I: 10_000n};
    assert.deepEqual([poolRedeem(under, 1n).pay, poolRedeem(under, 1n).lock], [0n, 1n]);
  });
  it('a flat pool locks nothing, also for dust; a pool without equity pays nothing and locks nothing', () => {
    const flat = {A: 100_000_000_000n, L: 0n, E: 500_000_000n, F: 500_000_000n, I: 0n};
    assert.deepEqual([poolRedeem(flat, 1n).lock, poolRedeem(flat, 1n).pay], [0n, 0n]);
    assert.deepEqual([poolRedeem(flat, flat.A).lock, poolRedeem(flat, flat.A).pay], [0n, 500_000_000n]);
    const empty = {A: 10n, L: 0n, E: 0n, F: 0n, I: 0n};
    assert.deepEqual([poolRedeem(empty, 10n).lock, poolRedeem(empty, 10n).pay], [0n, 0n]);
  });
  it('a deposit cannot take the combined supply past 64 bits, costs at most the amount and never dilutes', () => {
    const big = {A: U64 - 10_000_000n - 15n, L: 10_000_000n, E: 92_233_720_368_547_758n, F: 92_233_720_368_547_758n, I: 0n};
    assert.equal(poolDeposit(big, 1n), null);
    const room = {...big, A: big.A - 400n};
    const d = poolDeposit(room, 1n);
    assert.ok(d && d.next.A + d.next.L <= U64 && d.cost <= 1n);
    assert.ok(poolRedeem(d.next, d.minted));
    const dear = {A: 1n, L: 0n, E: 100n, F: 100n, I: 0n};
    const one = poolDeposit(dear, 199n);
    assert.deepEqual([one.minted, one.cost], [1n, 100n]);
    assert.ok(poolRedeem(one.next, one.minted).pay <= one.cost);
    assert.ok(one.next.E * (dear.A + dear.L) >= dear.E * (one.next.A + one.next.L));
  });
});

describe('the validator refuses a broken specification', () => {
  const ix = (i, id) => i.instructions.find(x => x.id === id);
  const calls = (i, id) => ix(i, id).checks.filter(c => c.error === 'callee');

  it('invalid JSON', () => {
    const dir = join(SCRATCH, 'broken-json');
    cpSync(DIR, dir, {recursive: true});
    writeFileSync(join(dir, 'spec', 'terms.json'), '{');
    has(checkSpec(dir).errors, /terms\.json/);
  });

  it('duplicate ids, unknown references, unused and unknown errors', () => {
    has(mutated('terms', t => { t.constants.push({...t.constants[0]}); }), /duplicate/);
    has(mutated('instructions', i => { ix(i, 'launch.sweep').checks[2].error = 999; }), /launch\.sweep: check 3 uses unknown error 999/);
    has(mutated('errors', e => { e.programs.launch.codes.push({code: 950, name: 'unused', meaning: 'x'}); }), /code 950 \(unused\) is used by no check/);
    has(mutated('guarantees', g => { g.guarantees[0].instructions = ['launch.claim']; }), /G-001: unknown instruction launch\.claim/);
    has(mutated('instructions', i => { calls(i, 'launch.redeem')[0].cpi[0].contract = 'vault.withdrawVault'; }), /launch\.redeem: check \d+ invokes unknown CPI contract vault\.withdrawVault/);
    has(mutated('instructions', i => { delete ix(i, 'launch.sweep').checks.find(c => c.error === 'callee').cpi; }), /launch\.sweep: check \d+ must list its CPI invocations/);
  });

  it('layouts, forms and dispatch', () => {
    has(mutated('accounts', a => { a.accounts.find(x => x.id === 'curve').size = 400; }), /accounts\.curve: fields end at 408, size is 400/);
    has(mutated('accounts', a => { a.accounts.find(x => x.id === 'curve').fields[3].offset += 1; }), /accounts\.curve/);
    has(mutated('instructions', i => { ix(i, 'launch.redeem').forms[0].accounts = 16; }), /launch\.redeem: forms have 16 accounts, the account list allows 17/);
    has(mutated('instructions', i => { ix(i, 'launch.assertPosition').opcode = 18; }), /launch\.assertPosition: the first check must state opcode 18/);
    has(mutated('instructions', i => { ix(i, 'launch.deposit').opcode = 7; }), /instruction forms|launch\.deposit: the first check must state opcode 7/);
    has(mutated('cpi', c => { c.envelopes.find(e => e.instruction === 'launch.redeem').maxInvokeHeight = 0; }), /launch\.redeem invoke height 0 does not match its CPIs/);
    has(mutated('cpi', c => { c.envelopes.find(e => e.instruction === 'launch.assertPosition').maxInvokeHeight = 2; }), /launch\.assertPosition invoke height 2 does not match its CPIs/);
    has(mutated('cpi', c => { c.contracts.find(x => x.id === 'core.withdrawCollateral').forms = [7, 9]; }), /cpi\.core\.withdrawCollateral: forms must list the account counts/);
    has(mutated('cpi', c => { c.contracts.find(x => x.id === 'core.depositBuffer').data[0].value = '280'; }), /cpi\.core\.depositBuffer: value 280 at offset 0 does not fit u8/);
    has(mutated('terms', t => { const k = t.constants.find(c => c.id === 'MATCHER_EWMA_DECAY_SLOTS'); k.type = 'u64'; k.value = '65536'; }), /MATCHER_EWMA_DECAY_SLOTS \(u64 65536\) does not fit the u16/);
  });

  it('CPI invocations: order, conditions, accounts, privileges and signers', () => {
    has(mutated('instructions', i => { const c = calls(i, 'launch.buy')[0].cpi; [c[0], c[1]] = [c[1], c[0]]; }), /launch\.buy: the CPI invocations of its checks differ/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.redeem')) for (const x of c.cpi) if (x.contract === 'core.withdrawCollateral') x.when = 'pay = 0'; }), /launch\.redeem: the CPI invocations of its checks differ/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.redeem')) for (const x of c.cpi) if (x.contract === 'core.withdrawCollateral') x.accounts.owner = 'feeEscrow'; }), /launch\.redeem: check \d+: core\.withdrawCollateral needs owner signed with seeds, but feeEscrow is no program-derived account/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.buy')) for (const x of c.cpi) if (x.contract === 'token.mintTo') x.accounts.authority = 'escrow'; }), /launch\.buy: check \d+: token\.mintTo needs authority signed with seeds, but escrow is no program-derived account/);
    has(mutated('instructions', i => { ix(i, 'launch.graduate').accounts.find(a => a.name === 'market').writable = false; }), /launch\.graduate: check \d+ passes market read-only but core\.createMarket writes market/);
    has(mutated('instructions', i => { ix(i, 'launch.redeem').accounts.find(a => a.name === 'portfolio').writable = false; }), /launch\.redeem: check \d+ passes portfolio read-only/);
    has(mutated('instructions', i => { const x = calls(i, 'launch.buy')[0].cpi[0]; x.accounts.destination = x.accounts.source; }), /launch\.buy: check \d+ passes one account for two accounts of token\.transferChecked/);
    has(mutated('instructions', i => { delete ix(i, 'launch.graduate').checks.find(c => c.error === 'create').cpi[0].when; }), /launch\.graduate: the CPI invocations of its checks differ/);
    has(mutated('cpi', c => { c.contracts.find(x => x.id === 'core.claimReward').usedBy = ['launch.redeem']; }), /cpi\.core\.claimReward: usedBy differs/);
    has(mutated('cpi', c => { delete c.invocationOrder['feed.aggregate']; }), /feed\.aggregate: the CPI invocations of its checks differ/);
  });

  it('custody: who may withdraw from the pool and bind its matcher', () => {
    has(mutated('instructions', i => { const w = calls(i, 'launch.redeem').flatMap(c => c.cpi).find(x => x.contract === 'core.withdrawCollateral'); ix(i, 'launch.settleFees').checks.push({n: ix(i, 'launch.settleFees').checks.length + 1, error: 'callee', rule: 'x', cpi: [{...w, accounts: {...w.accounts, destination: 'feeEscrow'}}]}); }), /only Redeem, SettleLocked and RecoverOrphan may withdraw from the pool portfolio|launch\.settleFees/);
    has(mutated('cpi', c => { c.contracts.find(x => x.id === 'core.setPortfolioMatcher').usedBy.push('launch.redeem'); }), /created and bound to its matcher in Graduate only|usedBy differs/);
  });

  it('shared checks, literals and constants', () => {
    has(mutated('instructions', i => { delete i.sharedChecks; }), /instructions\.sharedChecks: the settle checks must be shared/);
    has(mutated('instructions', i => { i.sharedChecks[1].in = ['launch.redeem']; }), /instructions\.sharedChecks: the nav checks must be shared/);
    has(mutated('instructions', i => { const r = ix(i, 'launch.settleLocked').checks.find(c => /lastRefreshSlot/.test(c.rule)); r.rule = r.rule.replace('lockedMm >= cachedMm, ', ''); }), /launch\.settleLocked: (its checks do not contain the shared checks "nav" unchanged|no check contains the required rule)/);
    has(mutated('instructions', i => { const r = ix(i, 'launch.deposit').checks.find(c => /8,000/.test(c.rule)); r.rule = r.rule.replace('8,000', '9,000'); }), /launch\.deposit: (no rule contains "floor\(accrued x 8,000 \/ 10,000\)"|its checks do not contain the shared checks "settle" unchanged)/);
    has(mutated('terms', t => { t.constants.find(c => c.id === 'RESERVE_MULTIPLE').value = '4'; }), /RESERVE_MULTIPLE|no rule contains "I > floor\(E \/ 4\)"/);
    has(mutated('terms', t => { t.constants.find(c => c.id === 'LP_FEE_SHARE_BPS').value = '10001'; }), /LP_FEE_SHARE_BPS must be between 1 and 10,000|no rule contains/);
    has(mutated('terms', t => { t.constants = t.constants.filter(c => c.id !== 'SHARE_DECIMALS'); }), /missing constants: SHARE_DECIMALS/);
    has(mutated('terms', t => { t.identities = t.identities.filter(i => i.id !== 'TREASURY_OWNER'); }), /missing identities: TREASURY_OWNER/);
    has(mutated('terms', t => { t.constants.find(c => c.id === 'INVENTORY_DEN').value = '16'; }), /launch\.graduate: no rule contains "floor\(riskBase \/ 16\)"/);
    has(mutated('instructions', i => { const r = ix(i, 'launch.graduate').checks.find(c => c.rule.includes('slot - signedSlot <= 150')); r.rule = r.rule.replace('<= 150', '<= 1500'); }), /launch\.graduate: no rule contains "slot - signedSlot <= 150"/);
    has(mutated('terms', t => { t.constants.find(c => c.id === 'MARKET_MIN_MM').value = '0'; }), /./);
    has(mutated('terms', t => { t.tiers[3].clusters = ['devnet', 'mainnet']; }), /tier 3: a tier is compiled for the cluster of the release profile only/);
    has(mutated('terms', t => { t.venues[1].id = 1; }), /terms\.venues ids: duplicate 1/);
    has(mutated('terms', t => { t.tiers[5].id = 256; }), /tier id 256 does not fit one byte/);
  });

  it('guarantees and the release profile', () => {
    has(mutated('guarantees', g => { g.guarantees[3].evidence[0].level = 'proven'; }), /G-004/);
    has(mutated('guarantees', g => { g.guarantees.splice(4, 1); }), /G-00/);
    has(mutated('instructions', i => { ix(i, 'launch.redeem').accounts.find(a => a.name === 'holderQuote').name = 'treasury'; }), /treasury|launch\.redeem/);
    has(mutated('terms', t => { t.releaseProfile.cluster = 'mainnet-beta'; }), /terms\.releaseProfile: this generation is released for devnet only/);
    has(mutated('terms', t => { t.identities.find(i => i.id === 'QUOTE_MINT').value = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v'; }), /QUOTE_MINT is a forbidden collateral mint/);
    has(mutated('terms', t => { t.releaseProfile.forbiddenCollateral.pop(); }), /forbiddenCollateral must contain Es9vMFrz/);
    has(mutated('terms', t => { delete t.releaseProfile; }), /terms\.releaseProfile missing/);
    has(mutated('guarantees', g => { g.guarantees.pop(); }), /the inventory must be G-001 to G-031/);
    has(mutated('instructions', i => { ix(i, 'launch.settleLocked').accounts.find(a => a.name === 'marketFeed').kind = 'treasury'; }), /launch\.settleLocked: an exit instruction must not take a treasury account/);
    has(mutated('cpi', c => { c.envelopes[0].computeBudget = 0.5; }), /compute budget must be an integer/);
    has(mutated('instructions', i => { for (const id of ['launch.deposit', 'launch.redeem', 'launch.settleLocked', 'launch.recoverOrphan']) for (const c of ix(i, id).checks) c.rule = c.rule.replace('publishTime - now <= 30', 'publishTime - now <= 31'); i.sharedChecks[1].rows.forEach(r => { r.rule = r.rule.replace('publishTime - now <= 30', 'publishTime - now <= 31'); }); }), /no rule contains "publishTime - now <= 30"/);
    has(mutated('instructions', i => { ix(i, 'feed.aggregate').checks.find(c => c.error === 'create').when = 'always'; }), /feed\.aggregate: check \d+: a conditional create row carries its condition|the CPI invocations of its checks differ/);
  });

  it('the mutations of the seventh independent review: arithmetic and account predicates are bound outside the prose', () => {
    const rule = (i, id, re) => ix(i, id).checks.find(c => re.test(c.rule));
    const everywhere = (i, from, to) => { for (const x of i.instructions) for (const c of x.checks) c.rule = c.rule.split(from).join(to); for (const sh of i.sharedChecks) for (const r of sh.rows) r.rule = r.rule.split(from).join(to); };
    has(mutated('instructions', i => { const r = rule(i, 'launch.redeem', /ceil\(shares x num \/ den\)/); r.rule = r.rule.replace('ceil(shares x num / den)', 'floor(shares x num / den)'); }), /launch\.redeem: no check contains the required rule "num = 0/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.deposit', /T \+ minted/); r.rule = r.rule.replace('T + minted', 'A + minted'); }), /launch\.deposit: no check contains the required rule "T \+ minted/);
    has(mutated('instructions', i => { everywhere(i, 'carry = total - lpPart x 10,000', 'carry = 0'); }), /launch\.settleFees: no check contains the required rule "total = accrued x 8,000/);
    has(mutated('instructions', i => { ix(i, 'launch.redeem').effects = ['No field of the curve changes.']; }), /launch\.redeem: the effect "curve\.feeCarry = carry" is missing/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.deposit', /cost = ceil/); r.rule = r.rule.replace('cost = ceil(minted x E / T)', 'cost = floor(minted x E / T)'); }), /launch\.deposit: no check contains the required rule "cost = ceil/);
    has(mutated('instructions', i => { const x = ix(i, 'launch.redeem'); x.checks = x.checks.filter(c => !/incinerator/.test(c.rule)); x.checks.forEach((c, n) => { c.n = n + 1; }); }), /launch\.redeem: no check contains the required rule "holderShares is owned by SPL Token/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.settleLocked', /I = 0 and F = E/); r.rule = r.rule.replace('I = 0 and F = E', 'I = 0'); }), /launch\.settleLocked: no check contains the required rule "L > 0, I = 0 and F = E/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.settleLocked', /^residual = 0/); r.rule = 'true.'; }), /launch\.settleLocked: no check contains the required rule "residual = 0/);
    has(mutated('instructions', i => { const e = ix(i, 'launch.settleLocked').effects; e[1] = e[1].replace('quote = pay', 'quote = 0'); }), /launch\.settleLocked: the effect "epoch = curve\.lockEpoch, shares = L, quote = pay/);
    has(mutated('instructions', i => { const e = ix(i, 'launch.settleLocked').effects; e[1] = e[1].replace('lockEpoch += 1', 'lockEpoch += 0'); }), /launch\.settleLocked: the effect/);
    has(mutated('instructions', i => { const e = ix(i, 'launch.redeem').effects; e[1] = e[1].replace('start = curve.lockedShares (before this redemption)', 'start = 0'); }), /launch\.redeem: the effect "start = curve\.lockedShares/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.redeem', /lockLot has no data/); r.rule = 'true.'; }), /launch\.redeem: no check contains the required rule "lockLot has no data/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.collectLocked', /due = floor/); r.rule = r.rule.replace('floor(P x b / U) - floor(P x a / U)', 'floor(P x (b - a) / U)'); }), /launch\.collectLocked: no check contains the required rule "due = floor\(P x b \/ U\)/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.collectLocked', /lot\.collected = 0/); r.rule = 'true.'; }), /launch\.collectLocked: no check contains the required rule "lot\.collected = 0/);
    has(mutated('instructions', i => { ix(i, 'launch.collectLocked').effects = ['Nothing.']; }), /launch\.collectLocked: the effect "lot\.collected = 1" is missing/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.collectLocked', /its epoch field = lot\.epoch/); r.rule = r.rule.replace('its epoch field = lot.epoch', 'its epoch field = curve.lockEpoch'); }), /launch\.collectLocked: no check contains the required rule "its epoch field = lot\.epoch/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.collectLocked', /lot\.holder = holder/); r.rule = r.rule.replace('lot.holder = holder', 'lot.holder = curve'); }), /launch\.collectLocked: no check contains the required rule "with lot\.curve = the curve/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.settleLocked', /releaseEscrow = curve\.releaseEscrow/); r.rule = r.rule.replace('releaseEscrow = curve.releaseEscrow', 'releaseEscrow = curve.escrow'); }), /launch\.settleLocked: no check contains the required rule/);
    has(mutated('instructions', i => { const r = rule(i, 'launch.resetEmptyCurve', /share mint supply is 0/); r.rule = 'The share mint supply is 1.'; }), /launch\.resetEmptyCurve: no check contains the required rule/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.deposit')) for (const x of c.cpi) if (x.contract === 'token.mintTo') { x.bind = {shares: 'minted'}; } }), /launch\.deposit: check \d+ (binds shares, which is no variable data field of token\.mintTo|must bind the amount of token\.mintTo)/);
    has(mutated('instructions', i => { i.sharedChecks[1].rows = i.sharedChecks[1].rows.slice(0, 1); }), /instructions\.sharedChecks: the nav checks must be shared/);
    has(mutated('cpi', c => { c.contracts.find(x => x.id === 'core.initPortfolio').signerSeeds = []; }), /cpi\.core\.initPortfolio: an account signs with seeds but no signer seeds are given/);
    has(mutated('cpi', c => { c.envelopes.find(e => e.instruction === 'launch.graduate').maxInvokeHeight = 2; }), /launch\.graduate invoke height 2 is below its nested CPIs/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.redeem')) for (const x of c.cpi) if (x.contract === 'core.withdrawCollateral') delete x.form; }), /launch\.redeem: check \d+ must say which account form of core\.withdrawCollateral it uses/);
    has(mutated('instructions', i => { for (const c of calls(i, 'launch.redeem')) for (const x of c.cpi) if (x.contract === 'core.withdrawCollateral') x.bind.amount = 'shares'; }), /launch\.redeem: the CPI invocations of its checks differ/);
  });

  it('refuses incorrect CPI amount sources even when both generated inputs agree', () => {
    const id = 'launch.collectLocked';
    for (const amount of ['holderQuote', 'shares']) {
      const errors = mutatedSpec({
        instructions: i => { calls(i, id)[0].cpi[0].bind.amount = amount; },
        cpi: c => { c.invocationOrder[id][0] = c.invocationOrder[id][0].replace('amount = due', `amount = ${amount}`); },
      });
      has(errors, /launch\.collectLocked: CPI amount sources differ/);
      assert.ok(errors.every(e => !e.includes('invocationOrder')));
    }
    const wire = (c, id) => c.contracts.find(x => x.id === id).data[1];
    has(mutated('cpi', c => { wire(c, 'token.mintTo').type = 'i64'; }), /cpi\.token\.mintTo: amount must be the bound u64 field/);
    has(mutated('cpi', c => { wire(c, 'core.depositBuffer').value = 'price'; }), /cpi\.core\.depositBuffer: amount must be the bound u64 field/);
    has(mutatedSpec({
      instructions: i => { calls(i, 'launch.graduate').flatMap(c => c.cpi).find(x => x.contract === 'core.depositBuffer').bind.amount = 'price'; },
      cpi: c => { c.invocationOrder['launch.graduate'] = c.invocationOrder['launch.graduate'].map(x => x.replace('amount = bufferSeed', 'amount = price')); },
    }), /launch\.graduate: CPI amount sources differ/);
  });

  it('refuses semantic mutations of the lock lifecycle after re-rendering', () => {
    const mutateEffect = (id, from, to) => i => {
      ix(i, id).effects = ix(i, id).effects.map(e => e.replace(from, to));
    };
    const mutateRule = (id, selector, from, to) => i => {
      const check = ix(i, id).checks.find(c => selector.test(c.rule));
      check.rule = check.rule.replace(from, to);
    };
    const cases = [
      ['Redeem bounds active supply', 'launch.redeem', mutateRule('launch.redeem', /shares <= A/, 'shares <= A', 'shares <= L'), 'rule 20'],
      ['Unsigned share amount', 'launch.redeem', i => { ix(i, 'launch.redeem').data[1].type = 'i64'; }, 'data'],
      ['Unsigned lot number', 'launch.redeem', i => { ix(i, 'launch.redeem').data[4].type = 'i32'; }, 'data'],
      ['Graduate initializes empty locks', 'launch.graduate', mutateEffect('launch.graduate', 'lockedShares = 0', 'lockedShares = 1'), 'effects'],
      ['Redeem stores the current epoch', 'launch.redeem', mutateEffect('launch.redeem', 'epoch = curve.lockEpoch', 'epoch = 0'), 'effects'],
      ['Redeem stores the supplied lot', 'launch.redeem', mutateEffect('launch.redeem', 'bump, lot, epoch', 'bump, lot = 0, epoch'), 'effects'],
      ['Terminal epoch allows a zero lock', 'launch.redeem', mutateRule('launch.redeem', /last epoch number/, 'When lock > 0: ', ''), 'rule 24'],
      ['Redeem creates a 104-byte lot', 'launch.redeem', mutateRule('launch.redeem', /create lockLot/, '104 bytes', '96 bytes'), 'rule 28'],
      ['Settlement withdraws positive quote only', 'launch.settleLocked', mutateRule('launch.settleLocked', /When pay > 0/, 'pay > 0', 'pay >= 0'), 'rule 20'],
      ['Settlement creates a 32-byte record', 'launch.settleLocked', mutateRule('launch.settleLocked', /Create lockEpochEnd/, '32 bytes', '24 bytes'), 'rule 22'],
      ['Collection marks a zero-due lot', 'launch.collectLocked', mutateEffect('launch.collectLocked', 'lot.collected = 1', 'When due > 0, lot.collected = 1'), 'effects'],
      ['Collection reads the paid amount', 'launch.collectLocked', mutateRule('launch.collectLocked', /due = floor/, 'P = lockEpochEnd.quote', 'P = 0'), 'rule 10'],
      ['Collection derives the right endpoint', 'launch.collectLocked', mutateRule('launch.collectLocked', /due = floor/, 'b = a + lot.shares', 'b = lot.shares'), 'rule 10'],
      ['Collection requires a populated epoch record', 'launch.collectLocked', mutateRule('launch.collectLocked', /the epoch is settled/, 'lockEpochEnd has data', 'lockEpochEnd has no data'), 'rule 8'],
      ['Collection takes a writable lot', 'launch.collectLocked', i => { ix(i, 'launch.collectLocked').accounts.find(a => a.name === 'lockLot').writable = false; }, 'account lockLot'],
    ];
    for (const [label, id, mutate, expected] of cases) {
      const errors = mutated('instructions', mutate);
      assert.ok(errors.some(error => error.startsWith(`${id}: lock lifecycle ${expected} differ`)), `${label}: ${errors.join(', ')}`);
    }
    const id = 'launch.settleLocked';
    const errors = mutatedSpec({
      instructions: i => {
        const checks = ix(i, id).checks;
        const flat = checks.findIndex(c => c.error === 929);
        [checks[flat], checks[flat + 1]] = [{...checks[flat + 1], n: flat + 1}, {...checks[flat], n: flat + 2}];
      },
      errors: e => {
        const order = e.checkOrder[id];
        const flat = order.indexOf(929);
        [order[flat], order[flat + 1]] = [order[flat + 1], order[flat]];
      },
    });
    has(errors, /launch\.settleLocked: lock lifecycle check order differs/);
    assert.ok(errors.every(e => !e.includes('errors.json checkOrder')));
    has(mutated('accounts', a => {
      const curve = a.accounts.find(account => account.id === 'curve');
      const shares = curve.fields.find(f => f.name === 'lockedShares');
      const epoch = curve.fields.find(f => f.name === 'lockEpoch');
      [shares.name, epoch.name] = [epoch.name, shares.name];
    }), /accounts[.]curve: lock lifecycle layout differs/);
    for (const [pda, field, kind] of [['lockLot', 'lot', 'u64le'], ['lockEpochEnd', 'lock epoch', 'u32le']]) {
      has(mutated('pdas', p => { p.pdas.find(x => x.id === pda).seeds.find(s => s.value === field).kind = kind; }),
        new RegExp(`pdas\\.${pda}: lock lifecycle seeds or derivation differ`));
    }
  });

  it('the instruction set is the one this revision specifies', () => {
    const {errors, summary} = checkSpec(DIR);
    assert.deepEqual(errors, []);
    const spec = loadSpec(DIR);
    assert.deepEqual(spec.instructions.instructions.map(i => `${i.id}:${i.opcode}:${i.forms.map(f => f.accounts).join('/')}`), [
      'launch.open:0:11', 'launch.relaunch:8:13', 'launch.buy:1:9', 'launch.sell:3:9', 'launch.reopen:5:1', 'launch.graduate:6:20',
      'launch.settleFees:9:10', 'launch.sweep:10:5', 'launch.resetEmptyCurve:11:7', 'launch.deposit:12:15', 'launch.redeem:7:17',
      'launch.settleLocked:13:16', 'launch.collectLocked:14:8', 'launch.recoverOrphan:15:13', 'launch.assertPosition:17:2', 'feed.observe:0:4', 'feed.aggregate:1:5']);
    assert.equal(summary.guarantees, 31);
    assert.ok(!JSON.stringify(spec.cpi.contracts.map(c => c.callee)).includes('VAULT_PROGRAM'), 'no CPI into the upstream Vault');
    const assertion = spec.instructions.instructions.find(i => i.id === 'launch.assertPosition');
    assert.deepEqual([assertion.accounts.length, assertion.forms[0].dataLength, assertion.accounts.some(a => a.signer || a.writable)], [2, 10, false]);
  });
});

describe('a build input or release manifest against the release profile', () => {
  const terms = JSON.parse(readFileSync(join(DIR, 'spec', 'terms.json'), 'utf8'));
  const devnet = {cluster: 'devnet', genesisHash: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', quoteMint: 'Gh9ZwEmdLJ8DscKNTkTqPbNwLNNBjuSzaG9Vp2KGtKJr'};
  it('accepts the Devnet profile', () => { assert.deepEqual(checkReleaseInput(terms, devnet), []); });
  it('refuses a real-collateral or Mainnet manifest with otherwise valid terms', () => {
    assert.match(checkReleaseInput(terms, {...devnet, quoteMint: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v'}).join('; '), /real collateral is not permitted/);
    assert.match(checkReleaseInput(terms, {...devnet, cluster: 'mainnet-beta', genesisHash: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'}).join('; '), /cluster mainnet-beta is not the release profile's cluster devnet; .*genesis hash of an excluded cluster is not permitted/);
    assert.match(checkReleaseInput(terms, {...devnet, quoteMint: ''}).join('; '), /not a 32-byte public key/);
    assert.match(checkReleaseInput(terms, {...devnet, quoteMint: '   '}).join('; '), /not a 32-byte public key/);
    assert.match(checkReleaseInput(terms, {...devnet, quoteMint: 'Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB'}).join('; '), /real collateral is not permitted/);
    assert.equal(isKey32('11111111111111111111111111111111'), true);
    assert.equal(isKey32('EPjFWdd5AufqSSqe'), false);
  });
  it('requires the manifest, the build input and the observed cluster to agree', () => {
    const other = '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU';
    const seen = {genesisHash: devnet.genesisHash, dexQuoteMint: devnet.quoteMint};
    assert.match(checkReleaseManifest(terms, devnet, {...devnet}, seen).join('; '), /explicit release build required/);
    assert.match(checkReleaseManifest(terms, devnet, {...devnet, quoteMint: other}, seen).join('; '), /manifest quoteMint differs from the build input/);
    assert.match(checkReleaseManifest(terms, devnet, {...devnet}, {...seen, genesisHash: '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'}).join('; '), /target cluster's genesis hash differs/);
    assert.match(checkReleaseManifest(terms, devnet, {...devnet}, {...seen, dexQuoteMint: other}).join('; '), /quote mint stored in the DEX differs/);
    assert.match(checkReleaseManifest(terms, devnet, {...devnet}).join('; '), /no observation of the target cluster/);
  });

  it('a SPEC.md whose generated sections were not re-rendered', () => {
    has(mutated('terms', t => { t.constants.find(c => c.id === 'RESERVE_MULTIPLE').unit = 'x'; }, {rerender: false}), /SPEC\.md: generated section "constants" is out of date/);
  });
});
