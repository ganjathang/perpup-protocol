// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {STEPS, U64_MAX, fullBuffer, issued, newCurve, potCap, purchase, sale} from './curve-money.mjs';
import {replay, text, vectors} from './curve-money-vectors.mjs';
import {USDC} from './offer.mjs';
import {purchaseData} from './purchase.mjs';

const {curves, purchase: packet, offers} = vectors();
const byName = name => curves.find(c => c.name === name);
const steps = (name, kind) => byName(name).steps.filter(s => s.step === kind);
const refusals = name => byName(name).steps.filter(s => !s.result.ok).map(s => `${s.step}:${s.result.refusal}`);

test('every vector replays to itself, also through the command line', () => {
  for (const c of curves) assert.equal(text(replay(JSON.parse(text(c))).steps), text(c.steps), c.name);
  const script = fileURLToPath(new URL('curve-money-vectors.mjs', import.meta.url));
  const printed = execFileSync(process.execPath, [script, text(curves[0])], {encoding: 'utf8'});
  assert.equal(text(JSON.parse(printed).steps), text(curves[0].steps));
  assert.equal(new Set(offers.map(o => o.offer)).size, offers.length);
});

test('every target and fee fills, hands over and pays the protocol', () => {
  const lives = curves.filter(c => c.name.startsWith('life'));
  assert.equal(lives.length, 15);
  for (const c of lives) {
    assert.equal(c.steps.filter(s => s.step === 'handover' && s.result.ok).length, 1, c.name);
    const end = c.steps.at(-1).state;
    assert.deepEqual([end.feeEscrow, end.reserveEscrow], [0n, 0n], c.name);
  }
});

test('a full curve holds its whole buffer, also at the lowest fee and after the last capped purchase', () => {
  for (const c of curves.filter(c => c.name.startsWith('life'))) {
    for (const {state} of c.steps) if (state.reserve === state.target) assert.equal(state.buffer, fullBuffer(state), c.name);
  }
});

test('limits are met exactly and missed by one', () => {
  assert.deepEqual(refusals('limits met exactly and missed by one'), ['purchase:maxSpend', 'purchase:buyShares', 'sale:sellMinimum']);
  const [, , , met] = steps('limits met exactly and missed by one', 'purchase');
  assert.equal(met.result.total, met.args.maxSpend);
  assert.equal(met.result.minted, met.args.minShares);
});

test('the holders keep their part through a sweep, and every ending says where buffer and pool part go', () => {
  const swept = byName('a sweep by anyone leaves the part of the holders').steps;
  const at = swept.findIndex(s => s.step === 'sweep');
  for (const key of ['buffer', 'pot', 'pool', 'reserve']) assert.equal(swept[at].state[key], swept[at - 1].state[key]);
  assert.equal(swept[at].result.donations, 18n);

  for (const name of ['last sale', 'last sale after an outside burn']) {
    const after = steps(name, 'sale').at(-1).state;
    assert.equal(after.pot, 0n);
    assert.ok(after.buffer > 0n && after.pool > 0n && after.ownerless === 0n, name);
  }
  assert.ok(steps('reset after all shares were burned', 'reset')[0].state.buffer > 0n);
  for (const [name, kind] of [['overtaken and emptied by the last sale', 'sale'], ['overtaken and emptied by a burn and a reset', 'reset']]) {
    const after = steps(name, kind).at(-1).state;
    assert.deepEqual([after.buffer, after.pool, after.pot], [0n, 0n, 0n], name);
    assert.ok(after.ownerless > 0n);
    assert.equal(refusals(name).at(-1), 'purchase:overtaken');
  }
});

test('the handover gives the LPs\' part to the capital up to the shares above the target', () => {
  for (const [name, limited] of [['graduation with pot and pool part', false], ['graduation at the capital limit', true]]) {
    const all = byName(name).steps;
    const at = all.findIndex(s => s.step === 'handover' && s.result.ok);
    const [before, done] = [all[at - 1].state, all[at]];
    assert.ok(before.pot > 0n && before.pool > 0n);
    const extra = done.result.capital - before.target;
    assert.equal(extra, limited ? before.supply - before.target : before.pot + before.pool);
    assert.equal(done.result.toBuffer, before.buffer + before.pot + before.pool - extra);
  }
  assert.deepEqual(refusals('graduation refused below the target in shares'), ['handover:notFull', 'handover:supplyBelowTarget']);
});

test('refusals of the remaining steps', () => {
  const s = newCurve({target: 100n * USDC, curveFee: 100n});
  const buy = (state, extra) => purchase(state, {net: USDC, maxSpend: U64_MAX, minShares: 0n, epoch: 0n, resetNonce: 0n, release: 1n, ...extra});
  const held = buy(s).state;
  const cases = [
    [buy(s, {net: 0n}), 'buyZero'], [buy(s, {epoch: 1n}), 'buyEpoch'], [buy(s, {resetNonce: 1n}), 'buyNonce'], [buy(s, {release: 2n}), 'buyRelease'],
    [buy(s, {net: U64_MAX + 1n}), 'overflow'], [buy({...held, pool: U64_MAX, supply: held.supply, curveFee: 9_999n}, {net: 50n * USDC}), 'overflow'],
    [sale(s, {shares: 1n, minTotal: 0n}), 'sellShares'], [sale({...held, phase: 'frozen'}, {shares: 1n, minTotal: 0n}), 'sellPhase'],
    [STEPS.reset(held), 'resetSupply'], [STEPS.takeover(s), 'notOvertakable'], [STEPS.takeover(held), 'notOvertakable'],
    [STEPS.burn(held, {shares: held.supply + 1n}), 'burnShares'], [STEPS.reopen(held), 'notFrozen'],
  ];
  for (const [result, refusal] of cases) assert.deepEqual(result, {ok: false, refusal});
  // A bound curve keeps its release; holders buy on although the head moved.
  const later = STEPS.newRelease(held).state;
  assert.equal(buy(later, {release: 1n}).ok, true);
  assert.equal(buy(later, {release: 2n}).refusal, 'buyRelease');
});

test('a purchase with an old layout cannot be built', () => {
  const {data, ...fields} = packet;
  assert.equal(data.slice(0, 2), '02');
  assert.equal(data.length, 2 * 37);
  const {maxSpend, minShares, epoch, resetNonce, release} = fields;
  assert.throws(() => purchaseData({maxSpend, minShares, epoch, resetNonce, termsVersion: 1n, release}), TypeError);
  assert.throws(() => purchaseData({...fields, termsVersion: 1n}), TypeError);
});

/** Deterministic: xorshift on 64 bits. */
function random(seed) {
  let x = seed;
  const next = () => { x ^= (x << 13n) & U64_MAX; x ^= x >> 7n; x ^= (x << 17n) & U64_MAX; return x; };
  const below = n => next() % n;
  return {below, pick: list => list[Number(below(BigInt(list.length)))], amount: most => 1n + below(below(4n) ? most : 1n + below(1_000n))};
}

/** What the next buyer needs to fill the curve, or why nobody can. */
function fill(state) {
  let s = state;
  if (s.phase !== 'open' || s.reserve >= s.target || (s.supply === 0n && s.overtaken)) return null;
  if (s.supply === 0n && s.reserve > 0n) s = STEPS.reset(s).state;
  return purchase(s, {net: s.target - s.reserve, maxSpend: U64_MAX, minShares: 1n, epoch: s.epoch, resetNonce: s.resetNonce,
    release: s.supply === 0n ? s.head : s.bound});
}

function holds(s, sent, paid, received) {
  assert.ok(s.feeEscrow >= s.buffer + s.pot + s.pool + s.protocol + s.ownerless, 'fee escrow');
  assert.equal(s.reserveEscrow - sent.reserve, s.reserve, 'reserve escrow');
  assert.equal(s.feeEscrow - sent.fees, s.buffer + s.pot + s.pool + s.protocol + s.ownerless, 'exact without donations');
  assert.ok(s.pot <= potCap(s), 'cap');
  if (issued(s) === 0n) assert.deepEqual([s.pot, s.reserve], [0n, 0n]);
  if (s.phase !== 'graduated') {
    assert.ok(s.buffer <= fullBuffer(s), 'buffer above the full one');
    if (s.buffer !== 0n || !s.overtaken) assert.ok(s.buffer >= s.reserve * 80n / 10_000n, 'buffer short');
    if (s.reserve === s.target) assert.equal(s.buffer, fullBuffer(s));
  }
  assert.ok(paid <= received, 'paid out above paid in');
  const filled = fill(s);
  if (filled) assert.ok(filled.ok && filled.state.reserve === s.target, `cannot fill: ${filled.refusal}`);
}

test('random lives keep the invariants after every step', () => {
  const r = random(0x9e3779b97f4a7c15n);
  const tally = {};
  for (let life = 0; life < 20_000; life += 1) {
    const target = r.pick([1n, 7n, 10_000n, 1_000_000n]) * USDC;
    let s = newCurve({target, curveFee: r.pick([80n, 81n, 100n, 1_000n, 9_999n, 80n + r.below(9_920n)]), capBps: r.pick([2_000n, 2_000n, 500n, 10_000n])});
    let sent = {reserve: 0n, fees: 0n}, paid = 0n, received = 0n;
    for (let n = 0; n < 120 && !(s.overtaken && s.supply === 0n && s.reserve === 0n && s.buffer === 0n); n += 1) {
      const kind = r.pick(['purchase', 'purchase', 'purchase', 'purchase', 'sale', 'sale', 'sale', 'sweep', 'reopen', 'reset', 'burn', 'handover',
        'donate', 'newRelease', 'takeover']);
      if (s.phase === 'graduated' && kind !== 'sweep') break;
      if (['donate', 'newRelease', 'takeover', 'burn', 'handover'].includes(kind) && r.below(4n)) continue;
      const args = {
        purchase: () => ({net: r.amount(target), maxSpend: r.below(10n) ? U64_MAX : r.amount(2n * target), minShares: 0n,
          epoch: s.epoch, resetNonce: s.resetNonce, release: s.supply === 0n ? s.head : s.bound}),
        sale: () => ({shares: r.below(3n) ? r.amount(s.supply || 1n) : s.supply, minTotal: 0n, acceptZero: r.below(2n) === 0n}),
        burn: () => ({shares: r.below(2n) ? r.amount(s.supply || 1n) : s.supply}),
        donate: () => ({reserve: r.below(100n), fees: r.below(100n)}),
      }[kind]?.();
      const result = STEPS[kind](s, args);
      if (!result.ok) continue;
      tally[kind] = (tally[kind] ?? 0) + 1;
      const next = result.state;
      if (kind === 'purchase') {
        received += result.total;
        // The exact rounding bound: no unit above the capped part of the net amount, rounded up.
        assert.ok(result.entry <= (result.net * s.capBps + 9_999n) / 10_000n, `entry ${result.entry} for ${result.net}`);
      }
      if (kind === 'donate') { received += args.reserve + args.fees; sent = {reserve: sent.reserve + args.reserve, fees: sent.fees + args.fees}; }
      if (kind === 'sweep') {
        for (const key of ['buffer', 'pot', 'pool', 'reserve']) assert.equal(next[key], s[key], `sweep moved ${key}`);
        sent = {reserve: 0n, fees: 0n};
      }
      if (['sale', 'sweep', 'handover'].includes(kind)) paid += result.total;
      s = next;
      holds(s, sent, paid, received);
    }
  }
  for (const kind of Object.keys(STEPS)) assert.ok(tally[kind] > 50, `${kind} ran ${tally[kind]} times`);
});
