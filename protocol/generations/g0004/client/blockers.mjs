// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What still stands between a market and its end, found among all portfolios of the DEX on the chain. Each entry names
// the command that removes it, and anyone may send it.
import {SIZE, readPortfolio} from './core-accounts.mjs';
import {readable} from './reads.mjs';
import {CORE_INSOLVENT, liquidates, portfolioFrom, refreshed, unrefreshed} from './refreshed.mjs';

const DEX_AT = 8;

export async function blockers(site, node, wallet, pool) {
  const {market} = pool;
  const {state} = pool.found;
  if (state !== 'windDown' && state !== 'resolved') return [];
  const found = [];
  for (const account of await node.list(site.core, SIZE.portfolio, DEX_AT, site.dex)) {
    const {address} = account;
    const leg = readable(readPortfolio(account, site.core), 'a portfolio').legs.find(l => l.market === market && l.marketId === pool.found.marketId);
    if (!leg) continue;
    if (state === 'resolved') {
      // The pool claims its own gain in the instruction that pays out.
      if (leg.posPnl > 0n && address !== pool.portfolio) found.push({portfolio: address, command: 'claim'});
    } else if (leg.side !== 0) {
      const portfolio = await portfolioFrom(site, node, address, account);
      const {code} = await refreshed(site, node, wallet, [portfolio], [address]);
      if (code === null) found.push({portfolio: address, command: 'clear'});
      else if (code === CORE_INSOLVENT && await liquidates(site, node, wallet, portfolio)) found.push({portfolio: address, command: 'liquidate'});
      else found.push({portfolio: address, command: null, reason: unrefreshed(code)});
    }
  }
  return found;
}
