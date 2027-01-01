// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import test from 'node:test';
import {fileURLToPath} from 'node:url';
import {STEPS, U64_MAX, fullBuffer, issued, newCurve, potCap, purchase, sale} from './curve-money.mjs';
import {replay, text, vectors} from './curve-money-vectors.mjs';
import {KINDS, USDC} from './offer.mjs';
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
  const lives = curves.filter(c => c.name.includes('life'));
  assert.equal(lives.length, 15 + 8);
  for (const c of lives) {
    assert.equal(c.steps.filter(s => s.step === 'handover' && s.result.ok).length, 1, c.name);
    const end = c.steps.at(-1).state;
    assert.deepEqual([end.feeEscrow, end.reserveEscrow], [0n, 0n], c.name);
  }
});

test('a full curve holds its whole buffer, also at the lowest fee and after the last capped purchase', () => {
  for (const c of curves.filter(c => c.name.includes('life'))) {
    for (const {state} of c.steps) if (state.reserve === state.target) assert.equal(state.buffer, fullBuffer(state), c.name);
  }
});

test('limits are met exactly and missed by one', () => {
  assert.deepEqual(refusals('limits met exactly and missed by one'),
    ['purchase:buyEpoch', 'purchase:buyRelease', 'purchase:buyEpoch', 'purchase:buyRelease', 'purchase:maxSpend', 'purchase:buyShares', 'sale:sellMinimum']);
  const met = steps('limits met exactly and missed by one', 'purchase').at(-1);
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

test('a fair launch starts with its pool part up to the fee rate of the target and not one unit more', () => {
  for (const [name, pool, capital, toBuffer] of [['one unit below the limit', 15_999n, 2_015_999n, 16_000n],
    ['at the limit', 16_000n, 2_016_000n, 16_000n], ['one unit above the limit', 16_001n, 2_016_000n, 16_001n]]) {
    const all = byName(`fair launch: pool part ${name}`).steps;
    const at = all.findIndex(s => s.step === 'handover');
    const {ok, capital: paid, toBuffer: kept} = all[at].result;
    assert.deepEqual([ok, all[at - 1].state.pool, paid, kept], [true, pool, capital, toBuffer], name);
  }
});

test('the limit on the fees in the capital changes nothing before the start', () => {
  for (const [name, pool] of [['passed one unit below', 15_999n], ['met', 16_000n], ['passed one unit above', 16_001n]]) {
    const all = byName(`fair launch: trades after the pool part ${name} the limit`).steps;
    const first = all.findIndex(s => s.step === 'purchase' && s.args.net === 1_500_000n);
    assert.equal(all[first - 1].state.pool, pool, name);
    const at = all.findIndex(s => s.step === 'handover');
    const before = all[at - 1].state;
    const fees = all.slice(0, at).reduce((sum, s) => sum + (s.result.fee ?? 0n), 0n);
    assert.equal(before.protocol * 5n + before.carry, fees - before.buffer, `${name}: a fifth of all that the buffer left`);
    assert.ok(before.pool > 16_000n, name);
    assert.deepEqual([all[at].result.capital, all[at].result.toBuffer], [before.target + 16_000n, before.buffer + before.pool - 16_000n], name);
  }
});

test('refusals of the remaining steps', () => {
  const s = newCurve({target: 100n * USDC, curveFee: 100n});
  const buy = (state, extra) => purchase(state, {net: USDC, maxSpend: U64_MAX, minShares: 0n, epoch: 0n, release: 1n, ...extra});
  const held = buy(s).state;
  const cases = [
    [buy(s, {net: 0n}), 'buyZero'], [buy(s, {epoch: 1n}), 'buyEpoch'], [buy(s, {release: 2n}), 'buyRelease'],
    [buy(s, {net: U64_MAX + 1n}), 'overflow'], [buy({...held, pool: U64_MAX, supply: held.supply, curveFee: 9_999n}, {net: 50n * USDC}), 'overflow'],
    [sale(s, {shares: 1n, minTotal: 0n, acceptZero: false}), 'sellShares'], [sale({...held, phase: 'frozen'}, {shares: 1n, minTotal: 0n, acceptZero: false}), 'sellPhase'],
    [STEPS.reset(held), 'resetSupply'], [STEPS.takeover(s), 'notOvertakable'], [STEPS.takeover(held), 'notOvertakable'],
    [STEPS.burn(held, {shares: held.supply + 1n}), 'burnShares'], [STEPS.reopen(held), 'notFrozen'],
  ];
  for (const [result, refusal] of cases) assert.deepEqual(result, {ok: false, refusal});
  // A bound curve keeps its release; holders buy on although the head moved.
  const later = STEPS.newRelease(held).state;
  assert.equal(buy(later, {release: 1n}).ok, true);
  assert.equal(buy(later, {release: 2n}).refusal, 'buyRelease');
});

test('the entry is at most a fifth of the amount rounded up, which for one unit is one unit', () => {
  const s = newCurve({target: 2n * USDC, curveFee: 100n});
  const buy = (state, net) => purchase(state, {net, maxSpend: U64_MAX, minShares: 0n, epoch: 0n, release: 1n});
  const held = buy(s, USDC).state;
  const {fee, entry, total, minted} = buy(held, 1n);
  assert.deepEqual({pot: held.pot, fee, entry, total, minted}, {pot: 1_600n, fee: 1n, entry: 1n, total: 3n, minted: 199n});
});

test('a sale just before the start can bring more than the same shares have in the capital after it', () => {
  const s = newCurve({target: 1_000n * USDC, curveFee: 80n});
  const full = STEPS.reopen(purchase(s, {net: s.target, maxSpend: U64_MAX, minShares: 0n, epoch: 0n, release: 1n}).state).state;
  const shares = full.supply / 100n;
  const {out, fee, part, total} = sale(full, {shares, minTotal: 0n, acceptZero: false});
  assert.deepEqual({out, fee, part, total}, {out: 11_098_779n, fee: 88_791n, part: 710n, total: 11_010_698n});
  assert.equal(shares * STEPS.handover(full).capital / full.supply, 10_000_000n);
});

test('a purchase that was signed before a reset lands after it within its limits', () => {
  const {steps} = curves.find(({name}) => name === 'reset after all shares were burned');
  const reset = steps.findIndex(({step}) => step === 'reset');
  const [before, after] = [steps[reset - 1], steps[reset + 1]];
  assert.deepEqual(after.args, before.args);
  assert.equal(before.result.refusal, 'noHolders');
  assert.ok(after.result.ok && after.result.total <= after.args.maxSpend && after.result.minted >= after.args.minShares);
});

test('a purchase with an old layout cannot be built', () => {
  const {data, ...fields} = packet;
  assert.equal(data.slice(0, 2), '02');
  assert.equal(data.length, 2 * 35);
  const {maxSpend, minShares, epoch, release} = fields;
  assert.throws(() => purchaseData({maxSpend, minShares, epoch, termsVersion: 1n, release}), TypeError);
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
  return purchase(s, {net: s.target - s.reserve, maxSpend: U64_MAX, minShares: 1n, epoch: s.epoch,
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
    const target = r.pick([2n, 7n, 10_000n, 1_000_000n]) * USDC;
    const fair = life % 2 === 1;
    let s = newCurve({target, curveFee: r.pick([80n, 81n, 100n, 1_000n, 9_999n, 80n + r.below(9_920n)]), capBps: r.pick([2_000n, 2_000n, 500n, 10_000n]),
      kind: fair ? KINDS.fair : KINDS.curve});
    let sent = {reserve: 0n, fees: 0n}, paid = 0n, received = 0n;
    for (let n = 0; n < 120 && !(s.overtaken && s.supply === 0n && s.reserve === 0n && s.buffer === 0n); n += 1) {
      const kind = r.pick(['purchase', 'purchase', 'purchase', 'purchase', 'sale', 'sale', 'sale', 'sweep', 'reopen', 'reset', 'burn', 'handover',
        'donate', 'newRelease', 'takeover']);
      if (s.phase === 'graduated' && kind !== 'sweep') break;
      if (['donate', 'newRelease', 'takeover', 'burn', 'handover'].includes(kind) && r.below(4n)) continue;
      const args = {
        purchase: () => ({net: r.amount(target), maxSpend: r.below(10n) ? U64_MAX : r.amount(2n * target), minShares: 0n,
          epoch: s.epoch, release: s.supply === 0n ? s.head : s.bound}),
        sale: () => ({shares: r.below(3n) ? r.amount(s.supply || 1n) : s.supply, minTotal: 0n, acceptZero: r.below(2n) === 0n}),
        burn: () => ({shares: r.below(2n) ? r.amount(s.supply || 1n) : s.supply}),
        donate: () => ({reserve: r.below(100n), fees: r.below(100n)}),
      }[kind]?.();
      const result = STEPS[kind](s, args);
      if (!result.ok) continue;
      // The seller is paid from the pot with the sale's fee in it, before any cap.
      if (kind === 'sale') {
        const pot = s.pot + result.fee - (s.carry + result.fee) / 5n;
        assert.equal(result.part, fair ? 0n : args.shares === s.supply ? pot : pot * args.shares / issued(s));
      }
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
      if (fair) {
        assert.equal(s.pot, 0n, 'a fair launch has no pot');
        if (s.phase !== 'graduated') assert.ok(issued(s) <= 200n * s.reserve, 'issued above the reserve');
      }
      if (kind === 'handover') tally[fair ? 'fair handover' : 'curve handover'] = (tally[fair ? 'fair handover' : 'curve handover'] ?? 0) + 1;
    }
  }
  for (const kind of [...Object.keys(STEPS), 'fair handover', 'curve handover']) assert.ok(tally[kind] > 50, `${kind} ran ${tally[kind]} times`);
});

test('a sale pays the seller from the whole pot; the cap applies after the shares have left', () => {
  const small = steps('a sale of everything, smallest amounts', 'sale')[0];
  assert.deepEqual([small.args.minTotal, small.result.ok, small.result.total], [2n, true, 2n]);
  const large = byName('a sale of everything, largest target and fee').steps;
  const [bought, sold] = [large[0].state, large[1]];
  const fifth = (bought.carry + sold.result.fee) / 5n;
  assert.equal(sold.result.part, bought.pot + sold.result.fee - fifth);
  assert.equal(sold.result.total, sold.result.out - sold.result.fee + sold.result.part);
  // A partial sale takes its share of that pot, and only what stays is capped.
  const c = newCurve({target: 1_000_000n * USDC, curveFee: 9_999n});
  const held = purchase(c, {net: c.target / 2n, maxSpend: U64_MAX, minShares: 0n, epoch: 0n, release: 1n});
  const half = sale(held.state, {shares: held.minted / 2n, minTotal: 0n, acceptZero: false});
  const pot = held.state.pot + half.fee - (held.state.carry + half.fee) / 5n;
  assert.equal(half.part, pot * (held.minted / 2n) / issued(held.state));
  assert.equal(half.state.pot, potCap(half.state));
  assert.equal(half.state.pool, held.state.pool + pot - half.part - half.state.pot);
});

test('a step takes exactly its fields, each unsigned and inside its width, and nothing else', () => {
  const s = newCurve({target: 2n * USDC, curveFee: 80n});
  const buy = {net: 1_000n, maxSpend: 1_008_000n, minShares: 0n, epoch: 0n, release: 1n};
  const held = purchase(s, buy).state;
  const retired = {maxSpend: 1_008_000n, minShares: 0n, epoch: 0n, termsVersion: 1n, release: 1n};
  assert.deepEqual(purchase(s, retired), {ok: false, refusal: 'malformed'});
  assert.equal(replay({terms: {target: String(2n * USDC), curveFee: '80'}, steps: [{step: 'purchase', args: retired}]}).steps[0].result.refusal, 'malformed');
  const full = {purchase: buy, sale: {shares: 1n, minTotal: 0n, acceptZero: true}, burn: {shares: 1n}, donate: {reserve: 1n, fees: 1n},
    sweep: {}, reset: {}, newRelease: {}, takeover: {}, reopen: {}, handover: {}};
  assert.deepEqual(Object.keys(full).sort(), Object.keys(STEPS).sort());
  for (const [kind, args] of Object.entries(full)) {
    assert.equal(STEPS[kind](held, {...args, extra: 1n}).refusal, 'malformed', `${kind} with a further field`);
    for (const [name, value] of Object.entries(args)) {
      const {[name]: _, ...without} = args;
      assert.equal(STEPS[kind](held, without).refusal, 'malformed', `${kind} without ${name}`);
      if (typeof value === 'boolean') { assert.equal(STEPS[kind](held, {...args, [name]: 1n}).refusal, 'malformed'); continue; }
      const width = name === 'epoch' ? 16n : 64n;
      for (const bad of [-1n, 1n << width]) assert.equal(STEPS[kind](held, {...args, [name]: bad}).refusal, 'overflow', `${kind} ${name} ${bad}`);
      assert.equal(STEPS[kind](held, {...args, [name]: Number(value)}).refusal, 'malformed', `${kind} ${name} as a number`);
    }
  }
  for (const terms of [{capBps: -1n}, {epoch: 1n << 16n}, {head: -1n}]) assert.throws(() => newCurve({target: USDC, curveFee: 80n, ...terms}), RangeError);
});
