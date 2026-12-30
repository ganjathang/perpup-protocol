// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// One reading of a pool, from which the shown figures and the signed limits of a transaction are both computed. Nothing
// simulates the pool a second time for the same transaction: two simulations can meet two prices.
import {lineOf} from './lines.mjs';
import {readPrice, readShares} from './pool-accounts.mjs';
import {LOOK_FAR, depositOutcome, lastShares, poolValues, redemptionOutcome} from './pool-values.mjs';
import {Incomplete} from './reads.mjs';
import {portfolioAfter, portfolioOf, pricesFor, refreshed} from './refreshed.mjs';
import {readInputs} from './site.mjs';
import {readMint} from './token-accounts.mjs';

/** The kind of a price record that Pyth's publication fills: it has no looks. */
const PYTH_KIND = 2;
const looks = (portfolio, price) => price?.kind !== PYTH_KIND && portfolio.legs.some(leg => leg.side !== 0);
/** Whether the shares of an active pool are priced at a look of the execution's slot: it has a position, and a price with looks. */
export const pricedAtLook = ({found, inputs}) => found?.state === 'active' && Boolean(inputs.portfolio) && looks(inputs.portfolio, inputs.price);
/** A price record keeps the slot of its last look above the 16 bits of its distance. */
const LOOK_SLOT_SHIFT = 16n;

/**
 * `prices()` are the price steps of the pool's market, `{steps, old}`, and `snapshot()` is the reading behind them, each
 * done once. A builder that signs only some of the steps names them with `behind(steps)` before the pool is read. What a
 * command took from the account at `address`, `beside(address, check)` holds against that account in the snapshot's own reading.
 */
export function poolView(site, node, wallet, pool) {
  let prices, snapshot, witness;
  const view = {
    prices: () => (prices ??= pricesOf(site, node, wallet, pool)),
    behind(steps, old = null) {
      if (snapshot) throw new Error('the pool has been read already');
      prices = Promise.resolve({steps, old});
    },
    beside(address, check) {
      if (snapshot) throw new Error('the pool has been read already');
      witness = {address, check};
    },
    snapshot: () => (snapshot ??= poolSnapshot(site, node, wallet, pool, view.prices, witness)),
  };
  return view;
}

async function pricesOf(site, node, wallet, pool) {
  const [account] = await node.load([pool.market]);
  return pricesFor(site, node, wallet, [{legs: [{market: pool.market, side: 1, posPnl: 0n, ...lineOf(site).readMarket(account, site.core)}]}],
    pool.market);
}

/**
 * The pool's money after a look at the price, the refresh of its portfolio and the fee settlement: `values` of
 * `poolValues`, or `reason` why there are none, with `pricedAt`: the mark and its slot, or the look's slot, mark and look.
 * Every account behind the values, the pool's record and the share supply too, is of that one simulation, or of one answer
 * of the node where nothing has to be simulated.
 * While the pool has a position its shares are priced at a look of the execution's slot, so a look that is only stored
 * gives no figures: it has to be one of the same simulation.
 */
async function poolSnapshot(site, node, wallet, pool, pricesOnce, witness) {
  let {pool: record, shareSupply, portfolio, market, price} = pool.inputs;
  const unavailable = reason => Object.freeze({reason});
  if (pool.found.state !== 'active' || !portfolio || portfolio.dex !== pool.dex
      || portfolio.legs.length > 1 || portfolio.legs.some(leg => leg.market !== pool.market)) {
    return unavailable('the figures cannot be told in this state of the pool');
  }
  const beside = witness ? [witness.address] : [];
  let look = null;
  if (!portfolio.legs.length && witness) {
    const {inputs, others} = await readInputs(site, node, pool, beside);
    if (inputs.market.state !== 'active' || !inputs.portfolio || inputs.portfolio.legs.length) throw new Incomplete('the pool changed while it was read');
    ({pool: record, shareSupply, portfolio, market, price} = inputs);
    witness.check(others[0]);
  } else if (portfolio.legs.length) {
    const before = await portfolioOf(site, node, pool.portfolio);
    const prices = await pricesOnce();
    const now = await refreshed(site, node, wallet, [before], [pool.portfolio, pool.market, pool.price, pool.pool, pool.shareMint, ...beside],
      {own: pool.market, prices});
    if (now.code !== null) return unavailable(`the refresh of the pool could not be simulated (${now.code})`);
    if (witness) witness.check(now.accounts[5]);
    // The reserve of the position goes by the mark that the same simulation leaves.
    portfolio = portfolioAfter(site, now.accounts[0]);
    market = lineOf(site).readMarket(now.accounts[1], site.core);
    const source = now.accounts[2];
    price = readPrice(source);
    record = readShares(now.accounts[3], site.wrapper);
    const mint = readMint(now.accounts[4]);
    if (!record || !mint) throw new Incomplete('the simulated pool or its share mint cannot be read');
    shareSupply = mint.supply;
    if (looks(portfolio, price)) {
      const looked = now.steps.some(ix => ix.programId === source.owner && ix.keys[0].pubkey === pool.price);
      if (!looked || price.lookPrice === 0n) {
        return unavailable('the pool of the coin cannot be looked at now, and while there is a position the shares are priced only '
          + `at a look of the same slot: ask again${prices.old ? ` (${prices.old})` : ''}`);
      }
      look = {slot: price.look >> LOOK_SLOT_SHIFT, price: price.lookPrice};
    }
  }
  const pricedAt = Object.freeze({slot: look?.slot ?? market.lastOracleSlot, markPrice: market.markPrice,
    ...(look && {lookPrice: look.price})});
  return Object.freeze({values: Object.freeze(poolValues({...pool.inputs, pool: record, shareSupply, portfolio, market, price})), pricedAt});
}

/** A priced deposit at the values of `snapshot`, with the packet's limits applied. */
export function depositPreview({values, reason}, record) {
  if (!values) return {unavailable: reason};
  const {minted, cost, returned, loss, far, returnReason} = depositOutcome(values, {...record, maxLoss: record.maxForfeit ?? record.maxLoss});
  return {sharesMinted: minted, costUsdcBaseUnits: cost, returnedUsdcBaseUnits: returned,
    ...(loss !== undefined && {lossOnLeavingAtOnceUsdcBaseUnits: loss}),
    ...(returnReason && {returnReason}), ...(far && {othersWait: LOOK_FAR})};
}

/** The shares that keep a holder in the pool, where the last ones would leave something without one. */
function sharesToKeep(values, burned, shares) {
  const last = lastShares(values, burned, shares);
  return last && {sharesToKeep: last.keep, sharesToKeepCapped: last.capped};
}

/** A priced redemption at the values of `snapshot`, with the packet's limits applied. */
export function redemptionPreview({values, reason}, limits) {
  const {shares} = limits;
  if (!values || shares === 0n || shares > values.total) {
    return {unavailable: reason ?? 'the requested shares are outside the current supply'};
  }
  const {burned, kept, pay, fee, givenUp, far, returnReason} = redemptionOutcome(values, limits);
  if (returnReason) {
    return {freeNowUsdcBaseUnits: values.available, reservedUsdcBaseUnits: values.reserve, sharesBurned: 0n, sharesKept: shares, paymentUsdcBaseUnits: 0n, exitFeeUsdcBaseUnits: 0n,
      unpaidGainGivenUpUsdcBaseUnits: 0n, bufferGivenUpUsdcBaseUnits: 0n, returnReason};
  }
  return {freeNowUsdcBaseUnits: values.available, reservedUsdcBaseUnits: values.reserve, sharesBurned: burned, sharesKept: kept, paymentUsdcBaseUnits: pay, exitFeeUsdcBaseUnits: fee,
    unpaidGainGivenUpUsdcBaseUnits: givenUp.unpaidProfit, bufferGivenUpUsdcBaseUnits: givenUp.buffer,
    ...(far && {othersWait: LOOK_FAR}), ...sharesToKeep(values, burned, shares)};
}
