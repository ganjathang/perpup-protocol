// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Quotes from a curve record, the purchase that they lead to, and what the summary tells of it before it is signed.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {curveAddresses} from './addresses.mjs';
import {virtualQuote} from './curve-money.mjs';
import {vectors} from './curve-money-vectors.mjs';
import {quotePurchase, quoteSale} from './curve-quote.mjs';
import {sale} from './curve-sale.mjs';
import {SITE, address} from './exit-fixtures.mjs';
import {buy, sell} from './instructions/curve.mjs';
import {offerKey} from './offer.mjs';
import {purchaseData, readPurchase} from './purchase.mjs';
import {describe} from './summary.mjs';

const PHASE = {open: 0, frozen: 1, graduated: 2};
/** The fields of the record that stand for a state of the model. */
const recordOf = s => ({offer: 'an offer', target: s.target, feeBps: s.curveFee, epoch: Number(s.epoch), headVersion: s.bound,
  overtaken: Number(s.overtaken), reopened: Number(s.reopened), phase: PHASE[s.phase], virtualQuote: virtualQuote(s), virtualShares: s.virtualShares,
  reserve: s.reserve, kind: Number(s.kind), buffer: s.buffer, pot: s.pot, poolPart: s.pool, protocol: s.protocol, carry: s.carry, ownerlessHeld: s.ownerless});

test('a quote from the record is what the next step of every vector does', () => {
  const seen = {purchase: 0, sale: 0};
  for (const {name, steps} of vectors().curves) {
    for (let i = 1; i < steps.length; i += 1) {
      const {step, args, result} = steps[i];
      const {state} = steps[i - 1];
      const curve = recordOf(state);
      if (!result.ok || !(step in seen)) continue;
      seen[step] += 1;
      if (step === 'purchase') {
        const {bound, ...quoted} = quotePurchase(curve, {supply: state.supply, head: state.head}, args.net);
        assert.deepEqual(quoted, result, name);
        assert.deepEqual(bound, {epoch: args.epoch, release: args.release}, name);
      } else {
        assert.deepEqual(quoteSale(curve, state.supply, args.shares), result, name);
        assert.equal(sale(curve, state.supply, args.shares), result.total, name);
      }
    }
  }
  assert.ok(seen.purchase > 50 && seen.sale > 50);
});

test('what the curve refuses has no quote', () => {
  const {steps} = vectors().curves.find(c => c.name === 'overtaken and emptied by the last sale');
  const {state} = steps.at(-1);
  assert.deepEqual(quotePurchase(recordOf(state), {supply: 0n, head: state.head}, 1_000n), {ok: false, refusal: 'overtaken'});
  assert.throws(() => sale(recordOf(state), state.supply, 1n), /sellShares/);
  assert.throws(() => quoteSale({...recordOf(state), phase: 3}, 1n, 1n), /phase 3/);
});

const OFFER = {offer: offerKey({coin: SITE.mint, ...SITE.terms}), epoch: 2};
const ACCOUNTS = {user: address(51), userShares: address(52), userQuote: address(53)};
const LIMITS = {net: 5_000_000n, maxSpend: 5_060_000n, minShares: 990_000n};
const packet = (curve = OFFER) => buy(SITE, curve, {...ACCOUNTS, ...LIMITS, release: 3n});

test('a purchase carries the five fields, and data in another layout are refused', () => {
  const {data, keys} = packet();
  assert.deepEqual(readPurchase(data), {...LIMITS, epoch: 2, release: 3n});
  assert.equal(keys.length, 10);
  assert.deepEqual([keys[0].pubkey, keys[3].pubkey, keys[6].pubkey], Object.values(ACCOUNTS));
  for (const bad of [Buffer.concat([data, Buffer.alloc(1)]), data.subarray(0, -1), Buffer.from(data).fill(1, 0, 1)]) assert.throws(() => readPurchase(bad), /another layout/);
  assert.throws(() => purchaseData({...LIMITS, epoch: 2, release: undefined}), /missing \[release\]/);
});

test('the summary of a purchase tells the amount, the most, the least and the terms of its curve', async () => {
  const {summary, accounts} = await describe(SITE, {}, [packet()]);
  assert.deepEqual(summary, [{does: 'buys shares of the curve', curve: curveAddresses(SITE.curve, OFFER.offer, 2).curve, coin: SITE.mint, epoch: 2, releaseVersion: 3n,
    usdcBaseUnits: LIMITS.net, mostUsdcBaseUnits: LIMITS.maxSpend, leastShares: LIMITS.minShares, paidFrom: ACCOUNTS.userQuote, sharesTo: ACCOUNTS.userShares,
    targetUsdcBaseUnits: SITE.terms.target, curveFeeBps: SITE.terms.curveFee, tradingFeeBps: SITE.terms.tradingFee, leverage: SITE.terms.leverage, priceAccount: SITE.terms.priceAccount, poolFills: 'along the price path'}]);
  assert.deepEqual(accounts, []);
});

test('a purchase on a curve that its terms do not give is not told, so not signed', async () => {
  const other = {...SITE.terms, curveFee: SITE.terms.curveFee + 1n};
  await assert.rejects(describe(SITE, {}, [packet({...OFFER, offer: offerKey({coin: SITE.mint, ...other})})]), /not the one of the chosen terms/);
  await assert.rejects(describe(SITE, {}, [packet()], {terms: other}), /not the one of the chosen terms/);
  const {data, ...ix} = packet();
  const nextEpoch = Buffer.from(data);
  nextEpoch.writeUInt16LE(3, 25);
  await assert.rejects(describe(SITE, {}, [{...ix, data: nextEpoch}]), /not the one of the chosen terms/);
  const {terms: _, ...unnamed} = SITE;
  await assert.rejects(describe(unnamed, {}, [packet()]), /without the terms/);
  const old = Buffer.from(data);
  old[0] = 1;
  await assert.rejects(describe(SITE, {}, [{...ix, data: old}]), /cannot be told/);
});

test('the summary of a sale tells the market terms and the least payment in all', async () => {
  const sale = sell(SITE, OFFER, {...ACCOUNTS, shares: 7_000n, minOut: 41n, acceptZero: false});
  const {summary} = await describe({...SITE, epoch: OFFER.epoch}, {}, [sale]);
  assert.deepEqual(summary, [{does: 'sells shares to the curve', curve: curveAddresses(SITE.curve, OFFER.offer, 2).curve, coin: SITE.mint, epoch: 2,
    targetUsdcBaseUnits: SITE.terms.target, curveFeeBps: SITE.terms.curveFee, tradingFeeBps: SITE.terms.tradingFee,
    leverage: SITE.terms.leverage, priceAccount: SITE.terms.priceAccount, poolFills: 'along the price path', shares: 7_000n, from: ACCOUNTS.userShares, leastUsdcBaseUnits: 41n, paidTo: ACCOUNTS.userQuote, acceptsNothing: false}]);
  await assert.rejects(describe({...SITE, epoch: 2, terms: {...SITE.terms, curveFee: 96n}}, {}, [sale]), /chosen terms/);
});
