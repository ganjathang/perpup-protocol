// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The LP part against transactions the programs executed: every builder, every new account, the forms
// of a market, and the arithmetic of a pool against the amounts that really moved.
import assert from 'node:assert/strict';
import test from 'node:test';
import {readAccount} from './accounts.mjs';
import {epochEndAddress, isOwnAddress, lotAddress, lpRequestAddress, matcherContextAddress, poolAddress} from './addresses.mjs';
import {unpack} from './bytes.mjs';
import {setComputeUnitLimit} from './compute.mjs';
import {SIDE, isOpen, isTerminal, readMarket, readPortfolio} from './core-accounts.mjs';
import {valuationClosed} from './evidence.mjs';
import {loadSuite, releaseOf} from './fixtures/load.mjs';
import {publish} from './instructions/feed.mjs';
import * as lp from './instructions/lp.mjs';
import {FILL_MODE, refreshMarket, refreshPortfolio, trade} from './instructions/market.mjs';
import {markResolved} from './instructions/register.mjs';
import {poolContext} from './pool-context.mjs';
import {cohortPayment, poolValues, settledFees, settlementClosed} from './pool-values.mjs';

const {identities: ids, vectors, find} = loadSuite('lp');
const [SUPPLY_AT, AMOUNT_AT] = [36, 64];
const poolAt = accounts => readAccount('pool', accounts.get(ids.pool), ids.wrapper);
const contextOf = vector => poolContext(releaseOf(ids), ids.pool, poolAt(vector.before));
const requestAt = (vector, key) => readAccount('lpRequest', vector.before.get(key), ids.wrapper);
const portfolioAt = (accounts, key) => readPortfolio(accounts.get(key), ids.core);
const marketAt = (vector, accounts = vector.before) => readMarket(accounts.get(contextOf(vector).market), ids.core);
const withRequest = (vector, i) => ({...i, record: requestAt(vector, i.request)});
const isBuy = i => i.side === 'long';

function openingTrade(c, i, vector) {
  const pool = portfolioAt(vector.before, c.portfolio).legs.find(isOpen);
  const mode = pool && (pool.side === SIDE.long) === isBuy(i) ? FILL_MODE.handOver : FILL_MODE.opening;
  return [setComputeUnitLimit(1_400_000), publish(c.feedProgram, c), refreshMarket(c), ...(pool ? [refreshPortfolio(c, c.portfolio)] : []), trade(c, {...i, mode, isBuy: isBuy(i)})];
}

const BUILDERS = {
  RequestDeposit: (c, i) => [lp.requestDeposit(c, i)],
  RequestRedeem: (c, i) => [lp.requestRedeem(c, i)],
  ExecuteLpRequest: (c, i, vector) => [setComputeUnitLimit(1_400_000), lp.executeLpRequest(c, withRequest(vector, i))],
  CancelLpRequest: (c, i, vector) => [lp.cancelLpRequest(c, withRequest(vector, i))],
  CollectRequest: (c, i) => [lp.collectRequest(c, i)],
  SettleLocked: (c, i) => [lp.settleLocked(c, i)],
  CollectLocked: (c, i) => [lp.collectLocked(c, i)],
  SettleFees: c => [lp.settleFees(c)],
  ClaimFees: (c, i) => [lp.claimFees(c, i)],
  RedeemResolved: (c, i) => [lp.redeemResolved(c, i)],
  RecoverOrphan: c => [lp.recoverOrphan(c)],
  RefreshCapacity: (c, i) => [lp.refreshCapacity(c, i)],
  'Opening trade': openingTrade,
};

for (const vector of vectors.filter(v => !/^(MarkResolved|RecommendMarket|AssertPortfolio|Refreshes)/.test(v.name))) {
  test(`lp: ${vector.name} is byte for byte the instruction the real programs executed`, () => {
    const [, build] = Object.entries(BUILDERS).find(([start]) => vector.name.split(/[, ]/)[0] === start || vector.name.startsWith(`${start},`));
    assert.deepEqual(build(contextOf(vector), vector.inputs, vector), vector.instructions);
  });
}

test('every LP builder has a vector the programs accepted', () => {
  for (const start of Object.keys(BUILDERS)) assert.ok(vectors.some(v => v.name.startsWith(start) && !v.error), start);
});

test('AssertPortfolio and MarkResolved name the accounts of a real market', () => {
  const {inputs, instructions} = find('AssertPortfolio');
  assert.deepEqual([lp.assertPortfolio({wrapper: ids.wrapper, market: inputs.market}, inputs)], instructions);
  const resolved = find('MarkResolved of the real market');
  assert.deepEqual([markResolved(ids.register, resolved.inputs)], resolved.instructions);
});

test('a request that reserves a lot cannot be sent without it, and no other can name one', () => {
  const ready = find('ExecuteLpRequest, a redemption with a lot');
  const [c, i] = [contextOf(ready), withRequest(ready, ready.inputs)];
  assert.throws(() => lp.executeLpRequest(c, {...i, lot: null}), /has to be named/);
  const paid = find('ExecuteLpRequest, a deposit');
  assert.throws(() => lp.executeLpRequest(c, {...withRequest(paid, paid.inputs), lot: i.lot}), /no reserved lot/);
  // The owner may send the asset elsewhere; the return names that account instead of the recorded one.
  const old = find('CancelLpRequest, a deposit');
  const moved = lp.cancelLpRequest(contextOf(old), {...withRequest(old, old.inputs), destination: ids.vault});
  assert.equal(moved.keys[8].pubkey, ids.vault);
  assert.deepEqual([lp.cancelLpRequest(contextOf(old), {...withRequest(old, old.inputs), destination: undefined})], old.instructions);
});

test('requests, lots and epoch ends as the Wrapper wrote them', () => {
  const asked = find('RequestRedeem');
  const {inputs: i} = asked;
  const key = lpRequestAddress(ids.wrapper, ids.pool, i.user, i.nonce);
  const request = readAccount('lpRequest', asked.after.get(key), ids.wrapper);
  const {bump, ...fields} = request;
  assert.deepEqual(fields, {kind: 1, flags: i.flags, state: 0, nonce: i.nonce, pool: ids.pool, user: i.user, quoteAccount: i.userQuote, shareAccount: i.userShares,
    amount: BigInt(i.shares), minOut: 0n, requestSlot: BigInt(asked.slot), requestTime: BigInt(asked.unixTime), lot: i.lot, owedQuote: 0n, owedShares: 0n, maxForfeit: BigInt(i.maxForfeit)});
  assert.ok(isOwnAddress('lpRequest', request, key, ids.wrapper));
  assert.ok(!isOwnAddress('lpRequest', {...request, nonce: 9}, key, ids.wrapper));
  const lotKey = lotAddress(ids.wrapper, ids.pool, i.user, i.lot);
  const reserved = readAccount('lot', asked.after.get(lotKey), ids.wrapper);
  assert.deepEqual([reserved.number, reserved.epoch, reserved.pool, reserved.holder, reserved.start, reserved.lock], [i.lot, BigInt(i.epoch), ids.pool, i.user, BigInt(i.nonce), 0n]);
  assert.ok(isOwnAddress('lot', reserved, lotKey, ids.wrapper));

  const owed = find('ExecuteLpRequest, the destination missing');
  const receipt = readAccount('lpRequest', owed.after.get(owed.inputs.request), ids.wrapper);
  assert.equal(receipt.state, 3);
  assert.equal(receipt.owedShares, poolAt(owed.after).owedShares);
  assert.ok(receipt.owedShares > 0n && receipt.owedQuote === 0n);
  assert.ok(isOwnAddress('pool', poolAt(owed.after), poolAddress(ids.wrapper, poolAt(owed.after).mint, 0), ids.wrapper));
});

test('a new matcher context stands at the address of the next version', () => {
  const vector = find('RefreshCapacity');
  assert.equal(poolAt(vector.after).matcherCtx, matcherContextAddress(ids.wrapper, ids.pool, 1));
  assert.equal(portfolioAt(vector.after, contextOf(vector).portfolio).matcherCtx, matcherContextAddress(ids.wrapper, ids.pool, 1));
});

test('every form of a market account has the state the programs acted on', () => {
  const states = {'SettleFees': 'active', 'SettleFees, wind-down': 'windDown', 'SettleFees, resolved': 'resolved', 'SettleFees, the closed marker in 464 bytes': 'gone',
    'SettleFees, the closed marker in four bytes': 'gone', 'SettleFees, no account': 'gone', 'SettleFees, a System account with lamports': 'gone',
    "SettleFees, another program's account with the market's bytes": 'gone', 'SettleFees, one byte short': 'malformed', 'SettleFees, no magic': 'malformed'};
  assert.deepEqual(vectors.filter(v => v.name.startsWith('SettleFees')).map(v => v.name), Object.keys(states));
  for (const [name, state] of Object.entries(states)) {
    const vector = find(name);
    assert.equal(marketAt(vector).state, state, name);
    assert.equal(vector.error.includes('1407'), state === 'malformed', name);
  }
  assert.deepEqual(['active', 'windDown', 'resolved', 'gone', 'malformed'].filter(state => isTerminal({state})), ['resolved', 'gone']);
  const {before} = find('SettleFees');
  const {market} = contextOf(find('SettleFees'));
  const edited = change => { const data = Buffer.from(before.get(market).data); change(data); return readMarket({...before.get(market), data}, ids.core).state; };
  assert.equal(edited(data => { data[4] = 3; }), 'malformed');
  assert.equal(readMarket({...before.get(market), data: Buffer.from('DEAD')}, ids.core).state, 'malformed');
  assert.equal(readMarket({...before.get(market), data: Buffer.alloc(3)}, ids.core).state, 'malformed');
  assert.equal(readPortfolio(before.get(market), ids.core), null);
});

const tokens = (accounts, key) => unpack('u64', accounts.get(key).data, AMOUNT_AT);
function valuesOf(vector, accounts = vector.before) {
  const c = contextOf(vector);
  return poolValues({pool: poolAt(accounts), shareSupply: unpack('u64', accounts.get(c.shareMint).data, SUPPLY_AT), market: marketAt(vector, accounts), portfolio: portfolioAt(accounts, c.portfolio)});
}

test('a fee settlement moves exactly the amounts computed before it', () => {
  for (const name of ['SettleFees', 'SettleFees, wind-down', 'SettleFees, resolved', 'SettleFees, no account']) {
    const {before, after} = find(name);
    const c = contextOf(find(name));
    const {toCapital, treasury} = settledFees(poolAt(before), marketAt(find(name)));
    assert.equal(portfolioAt(after, c.portfolio).capital - portfolioAt(before, c.portfolio).capital, toCapital, name);
    assert.equal(poolAt(after).treasuryHeld - poolAt(before).treasuryHeld, treasury, name);
  }
  assert.ok(settledFees(poolAt(find('SettleFees').before), marketAt(find('SettleFees'))).treasury > 0n);
  // The swept buffer belongs to the liquidity providers whole.
  assert.ok(settledFees(poolAt(find('SettleFees, resolved').before), marketAt(find('SettleFees, resolved'))).toCapital >= 4_000_000n);
  // A buffer larger than the reward cannot have come back: all of it is income then.
  const [pool, market] = [poolAt(find('SettleFees, resolved').before), marketAt(find('SettleFees, resolved'))];
  assert.deepEqual(settledFees({...pool, feeCarry: 0n}, {...market, reward: 100n}), {toCapital: 80n, treasury: 20n});
  assert.deepEqual(settledFees({...pool, feeCarry: 0n, bufferRecorded: 1}, {...market, reward: 5n}), {toCapital: 4n, treasury: 1n});
});

test('the payment of a cohort, and every refusal, is the one of the program', () => {
  for (const vector of vectors.filter(v => v.name.startsWith('SettleLocked'))) {
    const values = valuesOf(vector);
    const closed = settlementClosed(marketAt(vector), BigInt(vector.slot));
    const economic = cohortPayment(values);
    // The program looks for locked shares before it looks at the market.
    const {feedProgram, portfolio, price, mintRef} = contextOf(vector);
    const valuation = valuationClosed({pool: poolAt(vector.before), market: marketAt(vector), portfolio: portfolioAt(vector.before, portfolio), now: BigInt(vector.unixTime), slot: BigInt(vector.slot),
      price: readAccount('price', vector.before.get(price), feedProgram), mintRef: readAccount('mintRef', vector.before.get(mintRef), feedProgram)});
    const code = economic.code === 1441 ? 1441 : closed?.code ?? valuation ?? economic.code;
    assert.equal(code, vector.error ? Number(/Custom\((\d+)\)/.exec(vector.error)[1]) : null, vector.name);
    if (vector.error) continue;
    const c = contextOf(vector);
    const end = readAccount('epochEnd', vector.after.get(epochEndAddress(ids.wrapper, ids.pool, c.lockEpoch)), ids.wrapper);
    assert.deepEqual(end, {epoch: c.lockEpoch, shares: values.locked, payment: economic.payment}, vector.name);
    assert.equal(tokens(vector.after, c.releaseEscrow) - tokens(vector.before, c.releaseEscrow), economic.payment, vector.name);
  }
});

test('the borders of a settlement', () => {
  const market = {state: 'active', lastOracleSlot: 1_000n, maxStaleness: 9_000n};
  const at = age => settlementClosed(market, 1_000n + age);
  assert.deepEqual([at(286n), at(287n)?.code, at(9_000n)?.code, at(9_001n)?.code], [null, 1471, 1471, 1413]);
  assert.equal(settlementClosed(market, 999n), null);
  assert.deepEqual([settlementClosed({state: 'windDown'}, 0n).needsRefresh, at(287n).needsRefresh, settlementClosed({state: 'gone'}, 0n)], [false, true, null]);
  const values = {locked: 1n, total: 1n, equity: 10n, pendingProfit: 0n, available: 10n};
  assert.deepEqual(cohortPayment(values), {code: null, payment: 10n});
  assert.equal(cohortPayment({...values, available: 9n}).code, 1443);
  assert.equal(cohortPayment({...values, equity: 0n, available: 0n}).payment, 0n);
});

test('the reserve of five margins, and what is not computed', () => {
  const waiting = find('SettleLocked, a position holds the reserve');
  const values = valuesOf(waiting);
  assert.ok(values.isPositioned && values.ordinary === 0n && values.available < values.equity);
  const c = contextOf(waiting);
  const portfolio = portfolioAt(waiting.before, c.portfolio);
  const pool = poolAt(waiting.before);
  const withMargin = (initialMargin, state = 'active') => poolValues({pool, shareSupply: 0n, market: {state, reward: 0n, buffer: 0n, openProfit: 0n, badDebtPaid: 0n},
    portfolio: {...portfolio, capital: 100n, lockedMargin: 3n, initialMargin}});
  // Equity 103: a fifth, rounded down, is 20.
  assert.deepEqual([0n, 1n, 20n, 21n].map(margin => withMargin(margin).available), [100n, 98n, 3n, 0n]);
  const owed = {...portfolio, legs: [{...portfolio.legs[0], profit: 1n}]};
  assert.equal(poolValues({pool, shareSupply: 0n, market: {state: 'resolved'}, portfolio: owed}), null);
  assert.equal(poolValues({pool, shareSupply: 0n, market: {state: 'malformed'}, portfolio}), null);
});
