// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What still stands between a market and its end, found among all portfolios of the DEX on the chain. Each entry names
// the command that removes it, and anyone may send it.
import {SIZE, readPortfolio} from './core-accounts.mjs';
import {CORE_INSOLVENT, liquidates, portfolioOf, refreshed, unrefreshed} from './refreshed.mjs';

const DEX_AT = 8;

export async function blockers(site, node, wallet, pool) {
  const {market} = pool;
  const {state} = pool.found;
  if (state !== 'windDown' && state !== 'resolved') return [];
  const addresses = await node.list(site.core, SIZE.portfolio, DEX_AT, site.dex);
  const accounts = await node.load(addresses);
  const found = [];
  for (const [i, address] of addresses.entries()) {
    const leg = readPortfolio(accounts[i], site.core)?.legs.find(l => l.market === market && l.marketId === pool.found.marketId);
    if (!leg) continue;
    if (state === 'resolved') {
      // The pool claims its own gain in the instruction that pays out.
      if (leg.posPnl > 0n && address !== pool.portfolio) found.push({portfolio: address, command: 'claim'});
    } else if (leg.side !== 0) {
      const portfolio = await portfolioOf(site, node, address);
      const {code} = await refreshed(site, node, wallet, [portfolio], [address]);
      if (code === null) found.push({portfolio: address, command: 'clear'});
      else if (code === CORE_INSOLVENT && await liquidates(site, node, wallet, portfolio)) found.push({portfolio: address, command: 'liquidate'});
      else found.push({portfolio: address, command: null, reason: unrefreshed(code)});
    }
  }
  return found;
}
