// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// What the curve does with money, step by step, for the harness to compare with what the programs do.
// Usage: node curve-money-vectors.mjs                        all cases
//        node curve-money-vectors.mjs <{terms, steps} as JSON>   the outcome of these steps
// Integers are decimal strings.
import {pathToFileURL} from 'node:url';
import {STEPS, U64_MAX, fullBuffer, newCurve} from './curve-money.mjs';
import {USDC, offerId} from './offer.mjs';
import {purchaseData} from './purchase.mjs';

export const TARGETS = [2n, 10_000n, 1_000_000n].map(whole => whole * USDC);
export const FEES = [80n, 81n, 100n, 1_000n, 9_999n];
const COIN = 'So11111111111111111111111111111111111111112';

/** A curve that records its steps. `step` returns the result of the model. */
function recorder(name, terms) {
  const steps = [];
  let state = newCurve(terms);
  const step = (kind, args = {}) => {
    const {state: after, ...result} = STEPS[kind](state, args);
    state = after ?? state;
    steps.push({step: kind, args, result, state});
    return {...result, state};
  };
  const bound = () => ({epoch: state.epoch, release: state.supply === 0n ? state.head : state.bound});
  return {
    step,
    get state() { return state; },
    buyArgs: (net, limits) => ({net, maxSpend: U64_MAX, minShares: 0n, ...bound(), ...limits}),
    buy(net, limits) { return step('purchase', this.buyArgs(net, limits)); },
    sell: (shares, minTotal = 0n, acceptZero = false) => step('sale', {shares, minTotal, acceptZero}),
    fill() { return this.buy(state.target - state.reserve); },
    case: () => ({name, terms: {target: terms.target, curveFee: terms.curveFee, capBps: state.capBps}, steps}),
  };
}

function life(target, curveFee) {
  const c = recorder(`life: target ${target / USDC} USDC, fee ${curveFee} bps`, {target, curveFee});
  const first = c.buy(target / 2n);
  c.buy(1n);
  c.sell(first.minted / 2n);
  c.sell(1n);                          // worth nothing: refused
  c.sell(1n, 0n, true);                // unless the seller accepts that
  c.buy(target);                       // cut to what the curve still takes
  c.buy(1n);                           // full
  c.step('sweep');
  c.step('reopen');
  c.sell(c.state.supply / 3n);
  c.fill();
  c.step('handover');
  c.step('sweep');
  return c.case();
}

function limits() {
  const c = recorder('limits met exactly and missed by one', {target: 10_000n * USDC, curveFee: 100n});
  c.buy(USDC, {epoch: 1n});            // another curve of the offer
  c.buy(USDC, {release: 2n});          // not the newest release
  c.buy(3_000n * USDC);
  c.buy(USDC, {epoch: 1n});
  c.buy(USDC, {release: 2n});          // not the one that the curve is bound to
  const probe = STEPS.purchase(c.state, c.buyArgs(500n * USDC));
  c.buy(500n * USDC, {maxSpend: probe.total - 1n});
  c.buy(500n * USDC, {minShares: probe.minted + 1n});
  c.buy(500n * USDC, {maxSpend: probe.total, minShares: probe.minted});
  const quoted = STEPS.sale(c.state, {shares: probe.minted, minTotal: 0n, acceptZero: false});
  c.sell(probe.minted, quoted.total + 1n);
  c.sell(probe.minted, quoted.total);
  return c.case();
}

/** A purchase of `net` and the sale of everything, asking for exactly what it must pay. */
function soldOut(name, terms, net, minTotal) {
  const c = recorder(name, terms);
  const bought = c.buy(net);
  c.sell(bought.minted, minTotal ?? STEPS.sale(c.state, {shares: bought.minted, minTotal: 0n, acceptZero: false}).total);
  return c.case();
}

function tinyTrades() {
  const c = recorder('one-unit trades do not lift the next entry above the cap', {target: 10_000n * USDC, curveFee: 1_000n});
  c.buy(5_000n * USDC);
  for (let i = 0; i < 40; i += 1) {
    const bought = c.buy(1n);
    c.sell(i % 2 ? bought.minted : 1n, 0n, true);
  }
  c.buy(100n * USDC);
  return c.case();
}

/** The entry is rounded up, so a purchase of one unit can pay one unit of entry: its whole amount again. */
function smallestEntry() {
  const c = recorder('a purchase of one unit pays an entry of one unit', {target: TARGETS[0], curveFee: 100n});
  c.buy(USDC);
  c.buy(1n, {maxSpend: 2n});
  c.buy(1n, {maxSpend: 3n, minShares: 199n});
  return c.case();
}

function strangersSweep() {
  const c = recorder('a sweep by anyone leaves the part of the holders', {target: 10_000n * USDC, curveFee: 300n});
  const bought = c.buy(4_000n * USDC);
  c.sell(bought.minted / 4n);
  c.step('donate', {reserve: 7n, fees: 11n});
  c.step('sweep');
  c.sell(c.state.supply);
  return c.case();
}

/** The last holder leaves; buffer and pool part wait for the next holders. */
function emptied(name, {burned = false, overtaken = false, byReset = false}) {
  const c = recorder(name, {target: 10_000n * USDC, curveFee: 9_999n});
  c.buy(3_000n * USDC);
  c.buy(1_000n * USDC);
  if (overtaken) { c.step('newRelease'); c.step('takeover'); }
  if (byReset) {
    // Signed before the burn, with no room in its limits.
    const quoted = STEPS.purchase(c.state, c.buyArgs(USDC));
    const signed = c.buyArgs(USDC, {maxSpend: quoted.total, minShares: quoted.minted});
    c.step('burn', {shares: c.state.supply});
    c.step('purchase', signed);        // no holders
    c.step('reset');
    c.step('purchase', signed);        // within the same limits, or refused after an overtaking
  } else {
    if (burned) c.step('burn', {shares: c.state.supply / 3n});
    c.sell(c.state.supply);
  }
  c.buy(100n * USDC);                  // the next holders, or refused after an overtaking
  c.step('sweep');
  return c.case();
}

function graduation(name, {limited = false, short = false}) {
  const c = recorder(name, {target: 10_000n * USDC, curveFee: 1_000n});
  c.step('handover');                  // not full
  const half = c.buy(5_000n * USDC);
  for (let i = 0; i < 20; i += 1) c.sell(c.buy(500n * USDC).minted);
  c.fill();
  // Leaves outstanding: the target and one unit, or one unit less than the target.
  if (limited || short) c.step('burn', {shares: c.state.supply - c.state.target - (short ? -1n : 1n)});
  c.step('handover');
  c.step('sweep');
  return {...c.case(), firstShares: half.minted, fullBuffer: fullBuffer(c.state)};
}

function curveCases() {
  return [
    ...TARGETS.flatMap(target => FEES.map(fee => life(target, fee))),
    limits(), tinyTrades(), smallestEntry(), strangersSweep(),
    soldOut('a sale of everything, smallest amounts', {target: TARGETS[0], curveFee: 80n}, 2n, 2n),
    soldOut('a sale of everything, largest target and fee', {target: TARGETS[2], curveFee: 9_999n}, TARGETS[2] - 1n),
    emptied('last sale', {}),
    emptied('last sale after an outside burn', {burned: true}),
    emptied('reset after all shares were burned', {byReset: true}),
    emptied('overtaken and emptied by the last sale', {overtaken: true}),
    emptied('overtaken and emptied by a burn and a reset', {overtaken: true, byReset: true}),
    graduation('graduation with pot and pool part', {}),
    graduation('graduation at the capital limit', {limited: true}),
    graduation('graduation refused below the target in shares', {short: true}),
  ];
}

/** Identities: two offers of one coin side by side, and the two ends of the trading fee. */
function offerCases() {
  const base = {coin: COIN, target: 10_000n * USDC, curveFee: 100n, leverage: 2n, priceAccount: COIN};
  return [10n, 11n, 1_000n].map(tradingFee => ({...base, tradingFee, offer: offerId({...base, tradingFee}).toString('hex')}));
}

export function vectors() {
  const purchase = {net: 5n * USDC, maxSpend: 6n * USDC, minShares: 1n, epoch: 2n, release: 3n};
  return {offers: offerCases(), purchase: {...purchase, data: purchaseData(purchase).toString('hex')}, curves: curveCases()};
}

/** Given steps as strings, for a world that the harness built itself. */
export function replay({terms, steps}) {
  // Integers arrive as strings; anything else reaches the model as it is and is refused there.
  const big = object => Object.fromEntries(Object.entries(object).map(([k, v]) => [k, typeof v === 'string' ? BigInt(v) : v]));
  const c = recorder('replay', big(terms));
  for (const {step, args = {}} of steps) c.step(step, big(args));
  return c.case();
}

export const text = value => JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? v.toString() : v));

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.stdout.write(text(process.argv[2] ? replay(JSON.parse(process.argv[2])) : vectors()));
}
