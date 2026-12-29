// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// For the harness: reads the accounts it dumped, predicts what a request will give and builds the
// depositor's instructions, so that both can be compared with the programs and the harness's own.
// Usage: node lp-vectors.mjs <json>
import {readMarket, readPortfolio} from './core-accounts.mjs';
import * as ix from './instructions/lp.mjs';
import {afterFill, holding} from './portfolio-assert.mjs';
import {readPrice, readRecord, readReference, readShares} from './pool-accounts.mjs';
import * as values from './pool-values.mjs';
import {readMint} from './token-accounts.mjs';

const input = JSON.parse(process.argv[2]);
const account = found => found && {owner: found.owner, data: Buffer.from(found.data, 'hex')};
const c = input.context;
const pool = readShares(account(input.accounts.pool), c.wrapper);
const market = readMarket(account(input.accounts.market), c.core);
const portfolio = readPortfolio(account(input.accounts.portfolio), c.core);
const shareSupply = readMint(account(input.accounts.shareMint)).supply;
const record = input.accounts.request && readRecord('request', account(input.accounts.request), c.wrapper);
const {price, mintRef} = input.accounts;
const inputs = {pool, dex: c.dex, shareSupply, market, portfolio, price: price && readPrice(account(price)), mintRef: mintRef && readReference(account(mintRef))};
const state = values.poolValues(inputs);
const hex = built => built && {program: built.programId, data: built.data.toString('hex'), keys: built.keys.map(k => [k.pubkey, k.isSigner, k.isWritable])};

let outcome = null;
if (record && values.asFound(inputs, market).state === 'active') {
  // A deposit's record holds its signed largest loss where a redemption's holds `maxForfeit`.
  outcome = record.kind === 0 ? values.depositOutcome(state, {...record, maxLoss: record.maxForfeit})
    : values.redemptionOutcome(state, {...record, shares: record.amount});
}
const built = Object.fromEntries(Object.entries(input.build ?? {}).map(([name, [builder, args]]) => {
  const given = {...args};
  for (const big of ['amount', 'minOut', 'fund', 'shares', 'maxForfeit', 'maxLoss',
    'marketId', 'quantity', 'pendingProfit', 'freeCapital', 'backing', 'effective']) {
    if (given[big] !== undefined) given[big] = BigInt(given[big]);
  }
  if (given.record) given.record = record;
  return [name, hex(ix[builder](c, given))];
}));
const clock = input.clock && {slot: BigInt(input.clock.slot), now: BigInt(input.clock.now)};
const {shares, held, minOut, flags} = input.redeem ?? {};
const redemption = shares === undefined ? null
  : values.resolvedRedemption(inputs, clock, BigInt(shares), {held: held === undefined ? undefined : BigInt(held), minOut: BigInt(minOut ?? 0), flags: flags ?? 1});
const steps = price ? values.markSteps(values.asFound(inputs, market), inputs.price.price) : null;
const last = input.last && values.lastShares(state, BigInt(input.last.extinguished), BigInt(input.last.held));
const holds = input.holder && holding(readPortfolio(account(input.holder), c.core), market, c.market, c.dex);
// Both sides of each trade: what the taker holds after a full fill, and what the maker holds.
const fills = input.fills?.map(({market: before, taker, maker, buys, quantity}) => {
  const market = readMarket(account(before), c.core);
  const [x, y] = [taker, maker].map(k => holding(readPortfolio(account(k), c.core), market, c.market, c.dex));
  const all = BigInt(quantity);
  return [afterFill(market, x, y, {buys, quantity: all}), afterFill(market, y, x, {buys: !buys, quantity: all})];
});
// What `request-redeem` signs for `shares` at this slippage, in basis points.
const limits = input.limits && values.redemptionLimits(state, {shares: BigInt(input.limits.shares)}, BigInt(input.limits.slippage));
console.log(JSON.stringify({state, outcome, record, limits, built, redemption, last, steps, holds, fills},
  (_, value) => (typeof value === 'bigint' ? value.toString() : value)));
