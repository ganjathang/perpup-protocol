// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// How the released line's market ends and its pool's shares are redeemed: wind-down, the positions cleared, resolved,
// the gains claimed, the locked shares settled, then `RedeemResolved`. Each step that status names has been simulated.
import {createHash} from 'node:crypto';
import {encodeBase58, keyBytes} from '../../../../client/lib/solana.mjs';
import {isOpen, portfoliosOf, readMarket, readPortfolio} from '../../g0003/client/core-accounts.mjs';
import * as core from '../../g0003/client/instructions/liquidation.mjs';
import * as lp from '../../g0003/client/instructions/lp.mjs';
import {refreshMarket} from '../../g0003/client/instructions/market.mjs';
import {SYSTEM_PROGRAM} from './addresses.mjs';
import {withRefreshes} from './attempt.mjs';
import {pack} from './bytes.mjs';
import {RELEASED} from './lines.mjs';
import {readable} from './reads.mjs';
import {need, ownPortfolio, portfolioOf} from './refreshed.mjs';
import {encodedRent} from './rent.mjs';
import {TOKEN_ACCOUNT_SIZE, balance, createTokenAccount} from './site.mjs';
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

/** The seed of the account that a payment is measured on. It is opened in simulations alone. */
const MEASURE_SEED = 'perpup payment';
const [CREATE_WITH_SEED, INITIALIZE_TOKEN_ACCOUNT] = [3, 18];

/** Opens an empty USDC account of the wallet's at an address that only the wallet can open: the two instructions. */
function emptyAccount(c, wallet, lamports) {
  const seed = Buffer.from(MEASURE_SEED);
  const address = encodeBase58(createHash('sha256').update(keyBytes(wallet)).update(seed).update(keyBytes(c.tokenProgram)).digest());
  const meta = (pubkey, isSigner, isWritable) => ({pubkey, isSigner, isWritable});
  return {address, opens: [
    {programId: SYSTEM_PROGRAM, keys: [meta(wallet, true, true), meta(address, false, true)],
      data: Buffer.concat([pack(['u32', CREATE_WITH_SEED], ['key', wallet], ['u64', BigInt(seed.length)]), seed,
        pack(['u64', lamports], ['u64', BigInt(TOKEN_ACCOUNT_SIZE)], ['key', c.tokenProgram])])},
    {programId: c.tokenProgram, keys: [meta(address, false, true), meta(c.quoteMint, false, false)],
      data: pack(['u8', INITIALIZE_TOKEN_ACCOUNT], ['key', wallet])}]};
}

/** What a holder's redemption is, without a least payment, for simulations. */
const paysTo = (c, wallet, shares, userShares, holderQuote) =>
  lp.redeemResolved(c, {holder: wallet, holderShares: userShares, holderQuote, shares, minOut: 0n, flags: 1});

/** Whether the redemption passes now: the refusal or null. */
async function redeemCode(node, wallet, c, shares, userShares, userQuote) {
  const [there] = await node.load([userQuote]);
  return (await node.simulate([...(there ? [] : [createTokenAccount(wallet, c.quoteMint)]), paysTo(c, wallet, shares, userShares, userQuote)], wallet, [])).code;
}

/**
 * The simulated payment of a redemption, or the refusal. It goes to an account that the same simulation opens empty, so that
 * what is there behind it is the payment: what an account held where a simulation starts, no other answer of a node tells.
 */
async function redemption(node, wallet, c, shares, userShares, userQuote) {
  const lamports = await node.rent(TOKEN_ACCOUNT_SIZE);
  const {address, opens} = emptyAccount(c, wallet, lamports);
  const {code, accounts} = await node.simulate([...opens, paysTo(c, wallet, shares, userShares, address)], wallet, [address]);
  if (code === null) {
    return {code, pay: balance({owner: c.tokenProgram, data: need(accounts[0], 'the simulated payment cannot be read, so none is told')})};
  }
  const refused = await redeemCode(node, wallet, c, shares, userShares, userQuote);
  if (refused !== null) return {code: refused};
  throw new Error(`the redemption passes now, but the payment cannot be told (${code}): it is simulated into an account that the wallet opens, `
    + `with ${lamports} lamports, which are not spent. Name the least you take (--min), or hold that much`);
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
  if (send === 'redeem') code = await redeemCode(node, wallet, c, args.shares, args.userShares, args.userQuote);
  else {
    const ixs = await endInstructions(site, node, wallet, send, {...args, portfolio: first?.portfolio}, c);
    ({code} = await node.simulate(ixs, wallet, [c.market]));
  }
  if (code !== null) return {send: null, waits: {reason: `${send} is refused now (${code})`, code}};
  return {send, ...(first && {portfolio: first.portfolio})};
}
