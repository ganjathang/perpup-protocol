// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How the released line's market ends and its pool's shares are redeemed: wind-down, the positions cleared, resolved,
// the gains claimed, the locked shares settled, then `RedeemResolved`. Each step that status names has been simulated.
import {isOpen, portfoliosOf, readMarket, readPortfolio} from '../../g0003/client/core-accounts.mjs';
import * as core from '../../g0003/client/instructions/liquidation.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';
import {refreshMarket} from '../../g0003/client/instructions/market.mjs';
import {withRefreshes} from './attempt.mjs';
import {RELEASED} from './lines.mjs';
import {Incomplete, readable} from './reads.mjs';
import {ownPortfolio, portfolioOf} from './refreshed.mjs';
import {encodedRent} from './rent.mjs';
import {balance, createTokenAccount} from './site.mjs';
import {RECORD_SIZE} from './pool-accounts.mjs';

/** What still stands between the market and its end among all portfolios of the DEX, with the command for each. */
export async function endBlockers(site, node, c, market) {
  if (market.state !== 'windDown' && market.state !== 'resolved') return [];
  const {size, holds: [, [offset]]} = portfoliosOf(c.dex);
  return (await node.list(c.core, size, offset, c.dex)).flatMap(account => {
    const portfolio = account.address;
    const leg = readable(readPortfolio(account, c.core), 'a portfolio').legs.find(found => found.market === c.market);
    if (market.state === 'windDown') return leg && isOpen(leg) ? [{portfolio, command: 'clear'}] : [];
    // The pool claims its own gain in the instruction that pays out.
    return leg?.profit > 0n && portfolio !== c.portfolio ? [{portfolio, command: 'claim'}] : [];
  });
}

/** The simulated payment of a redemption, or the refusal. */
async function redemption(node, wallet, c, shares, userShares, userQuote) {
  const [before] = await node.load([userQuote]);
  const pays = lp.redeemResolved(c, {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares, minOut: 0n, flags: 1});
  const {code, accounts} = await node.simulate([...(before ? [] : [createTokenAccount(wallet, c.quoteMint)]), pays], wallet, [userQuote]);
  if (code !== null) return {code};
  if (!accounts[0]) throw new Error('the simulated state of your USDC account cannot be read, so no payment is told');
  // The payment is what the simulation adds, so the account has to hold the same before and behind it.
  const [then] = await node.load([userQuote]);
  if (balance(then) !== balance(before)) throw new Incomplete('your USDC account moved while the payment was simulated');
  return {code, pay: balance({owner: c.tokenProgram, data: accounts[0]}) - balance(before)};
}

/** The settlement of the locked shares with the price update and the refresh of the pool in front, as far as they pass. */
export async function settlement(site, node, wallet, c, rent, addresses = []) {
  const [account] = await node.load([c.market]);
  const refreshes = readMarket(account, c.core).state === 'active'
    ? [refreshMarket(c), ...RELEASED.refresh(site, await portfolioOf(site, node, c.portfolio))] : [];
  return withRefreshes(node, wallet, refreshes, [lp.settleLocked(c, {payer: wallet, fund: encodedRent(rent, RECORD_SIZE.epochEnd)})], addresses);
}

export async function endInstructions(site, node, wallet, command, args, c) {
  const {portfolio, shares, held, minOut, flags, userQuote, userShares, rent} = args;
  if (command === 'wind-down') return [core.startWindDown(c, wallet)];
  if (command === 'resolve') return [core.resolveMarket(c)];
  if (command === 'clear' || command === 'claim') {
    if (!portfolio) throw new Error(`${command} needs a portfolio (--portfolio): status names them`);
    if (command === 'claim') {
      // The claim names the DEX, the market and the portfolio: no other market has to be read for it.
      await ownPortfolio(site, node, portfolio);
      return [core.claimResolved(c, portfolio)];
    }
    const [account] = await node.load([portfolio]);
    const found = readPortfolio(account, c.core);
    if (!found) throw new Error('the portfolio is not one of this program');
    const others = found.legs.map(leg => leg.market).filter(market => market !== c.market);
    const held = await portfolioOf(site, node, portfolio);
    const rest = RELEASED.refresh(site, {...held, legs: held.legs.filter(leg => leg.market !== c.market)});
    return (await withRefreshes(node, wallet, rest, [core.clearPosition(c, {owner: portfolio, others})])).instructions;
  }
  if (command === 'settle-locked') return (await settlement(site, node, wallet, c, rent)).instructions;
  if (command === 'settle-fees') return [lp.settleFees(c)];
  const amount = shares ?? held;
  const chosen = flags ?? 0;
  if (minOut === undefined) {
    const {code, pay} = await redemption(node, wallet, c, amount, userShares, userQuote);
    throw new Error(`name the least you take (--min): ${code === null ? `now ${amount} shares pay ${pay}` : `redeem is refused now (${code})`}`);
  }
  return [lp.redeemResolved(c, {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares: amount, minOut, flags: chosen})];
}

/** The next step of an ended or abandoned market towards the holder's redemption: `{send, portfolio?, waits?}`. */
export async function endStep(site, node, wallet, c, market, args) {
  if (market.state === 'malformed') return {send: null, waits: {reason: 'the market account cannot be read'}};
  const [first] = await endBlockers(site, node, c, market);
  const send = first?.command ?? (market.state === 'active' ? 'wind-down' : market.state === 'windDown' ? 'resolve'
    : c.record.lockedShares > 0n ? 'settle-locked' : 'redeem');
  let code;
  if (send === 'redeem') ({code} = await redemption(node, wallet, c, args.shares, args.userShares, args.userQuote));
  else {
    const ixs = await endInstructions(site, node, wallet, send, {...args, portfolio: first?.portfolio}, c);
    ({code} = await node.simulate(ixs, wallet, [c.market]));
  }
  if (code !== null) return {send: null, waits: {reason: `${send} is refused now (${code})`, code}};
  return {send, ...(first && {portfolio: first.portfolio})};
}
