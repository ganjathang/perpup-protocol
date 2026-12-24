// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {isEmpty, isOpen, readMarket, readPortfolio} from './core-accounts.mjs';
import {marginsOf} from './evidence.mjs';
import {healthOf, sideOf, takeoverOrder} from './health.mjs';
import {claimResolved, clearPosition, closeBankrupt, resolveMarket, takeOver} from './instructions/liquidation.mjs';

const plan = (action, reason, ...instructions) => ({action, reason, instructions});
const wait = reason => plan('wait', reason);
const dead = (leg, market) => {
  const {open, raw} = sideOf(leg, market);
  return raw > 0n && open < raw && leg.quantity * open / raw === 0n;
};

/**
 * Plans the next atomic step for one isolated pool. Accounts are RPC-shaped byte records
 * keyed by address, and slot is supplied by the caller. Clear and claim return their
 * portfolio address and honor skipPortfolios. Re-read after each transaction.
 */
export function planKeeper({context: c, accounts, slot, poolPortfolio, receiver, payer, feeAccount, skipPortfolios = new Set()}) {
  const market = readMarket(accounts.get(c.market), c.core);
  if (market.dex !== c.dex) return wait('The market could not be read for this DEX.');
  const portfolioAt = key => {
    const portfolio = readPortfolio(accounts.get(key), c.core);
    return portfolio?.dex === c.dex ? portfolio : null;
  };
  const pool = portfolioAt(poolPortfolio);
  if (!pool) return wait('The pool portfolio could not be read for this DEX.');
  const markets = new Map([[c.market, market]]);
  const position = pool.legs.find(leg => leg.market === c.market);
  let takeoverWait;
  if (market.state === 'active' && position && isOpen(position) && !dead(position, market)) {
    if (pool.legs.some(leg => leg.market !== c.market)) return wait('The pool has legs in other markets.');
    const health = healthOf(pool, markets, slot);
    if (health.status === 'insolvent') {
      return plan('bankruptcy', 'The pool cannot pay its loss. Close the position against the market buffer.',
        closeBankrupt(c, {owner: poolPortfolio, feeAccount, others: []}));
    }
    if (takeoverOrder(pool, markets, slot, c.market, health)) {
      const taker = portfolioAt(receiver);
      const {open, raw} = sideOf(position, market);
      const [, initial] = marginsOf(position, market, open, raw);
      if (receiver === poolPortfolio || !taker || taker.owner !== payer || taker.legs.length || taker.capital < initial) {
        takeoverWait = wait('A takeover requires an empty receiver owned by the signer with enough initial margin.');
      } else {
        return plan('takeover', 'The pool can pay its loss and Core allows a takeover.',
          takeOver(c, {owner: poolPortfolio, receiver, receiverOwner: payer, feeAccount, quantity: 0n, others: []}));
      }
    }
  }

  for (const owner of [...accounts.keys()].sort()) {
    if (skipPortfolios.has(owner)) continue;
    const portfolio = portfolioAt(owner);
    const leg = portfolio?.legs.find(leg => leg.market === c.market);
    if (!leg) continue;
    if (market.state === 'resolved' && leg.profit > 0n) {
      return {...plan('claim', 'Claim the portfolio’s share of the resolved market proceeds.',
        claimResolved(c, owner)), portfolio: owner};
    }
    const canClear = isOpen(leg) && (market.state === 'windDown' || dead(leg, market));
    if (canClear && (portfolio.legs.length === 1 || healthOf({...portfolio, legs: [leg]}, markets, slot).status !== 'insolvent')) {
      return {...plan('clear', 'Clear the position so Core can settle its proceeds.',
        clearPosition(c, {owner, others: []})), portfolio: owner};
    }
  }
  if (market.state === 'windDown' && isEmpty(market)) {
    return plan('resolve', 'All positions in the winding-down market are cleared. Fix the payout ratio.',
      resolveMarket(c));
  }
  return takeoverWait ?? wait(market.state === 'windDown' ? 'Open positions still need to be cleared.' : 'No keeper action is ready.');
}

/** Explain a trader close already attributed to Core and its custom error code. */
export function explainKeeperClose(code) {
  if (code !== 107) return null;
  return {
    reason: 'Core refused the close because a position could not cover its loss with the collateral available to it.',
    steps: [
      'If the pool is bankrupt, a keeper closes the pool position against the market buffer.',
      'The keeper clears your position. If the buffer covers the loss, this makes the covered profit available as collateral.',
      'If the loss exceeds the buffer, the keeper clears all remaining positions and resolves the market. A claim credits your share of the proceeds to your trading account. That share may be less than your full profit.',
      'Withdraw the available collateral from your trading account.',
    ],
  };
}
