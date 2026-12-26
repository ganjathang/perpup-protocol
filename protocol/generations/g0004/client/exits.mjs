// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The way out of everything a wallet holds in one coin, from what a public node answers. `holdings` of `holdings.mjs`
// says for each holding which command is next or what it waits for; `exitInstructions` builds that command. Nothing
// here signs, sends or asks a service. `site` names the programs and the coin:
// {curve, wrapper, core, adapterProgram, matcherProgram, dex, vault, quoteMint, tokenProgram, mint, epoch}.
// `node` is {load(addresses), list(program, size, offset, key), rent(size), clock()}: accounts as {owner, data} or
// null, the addresses of a program's accounts of that size with `key` at `offset`, lamports, and {slot, now}.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {curveAddresses} from '../../g0003/client/addresses.mjs';
import {reopen, sell} from '../../g0003/client/instructions/curve.mjs';
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {TOKEN_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';
import {readMarket, readPortfolio} from './core-accounts.mjs';
import {poolAddresses} from './graduation.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {readPrice, readRecord, readReference, readShares, requestAddress, lotAddress} from './pool-accounts.mjs';
import {asFound} from './pool-values.mjs';
import {readReleasedPool, releasedInstructions} from './released.mjs';
import {readMint, readTokenAccount} from './token-accounts.mjs';

const ATA_PROGRAM = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
const SYSTEM_PROGRAM = '11111111111111111111111111111111';

export const tokenAccountOf = (owner, mint) =>
  findProgramAddress([owner, TOKEN_PROGRAM, mint].map(key => pack(['key', key])), ATA_PROGRAM).address;

/** Creates the owner's associated token account where it is missing. */
export function createTokenAccount(owner, mint) {
  const meta = (pubkey, isSigner, isWritable) => ({pubkey, isSigner, isWritable});
  return {programId: ATA_PROGRAM, data: Buffer.from([1]), keys: [meta(owner, true, true), meta(tokenAccountOf(owner, mint), false, true),
    meta(owner, false, false), meta(mint, false, false), meta(SYSTEM_PROGRAM, false, false), meta(TOKEN_PROGRAM, false, false)]};
}

/** The coin's curve and, once its market has started, its pool with every account an instruction on it names. */
export async function readSite(site, node) {
  const curveKey = curveAddresses(site.curve, site.mint, site.epoch).curve;
  const poolKey = poolAddresses(site.wrapper, site.adapterProgram, site.mint, site.epoch, 0n).pool;
  const [curveAccount, poolAccount] = await node.load([curveKey, poolKey]);
  const curve = curveAccount?.owner === site.curve ? {key: curveKey, ...decodeAccount('curve', curveAccount.data)} : null;
  const released = readReleasedPool(poolAccount, site.wrapper);
  if (released) return {curve, pool: null, released: {record: released, key: poolKey}};
  const pool = readShares(poolAccount, site.wrapper);
  if (!pool) return {curve, pool: null};
  const at = poolAddresses(site.wrapper, site.adapterProgram, site.mint, site.epoch, pool.number);
  const [marketAccount, portfolio, shareMint, price, mintRef] = await node.load([pool.market, pool.portfolio, pool.shareMint, pool.price, pool.mintRef]);
  const c = {wrapper: site.wrapper, pool: poolKey, shareMint: pool.shareMint, market: pool.market, portfolio: pool.portfolio, price: pool.price,
    mintRef: pool.mintRef, rewardRecipient: at.rewardRecipient, feeEscrow: pool.feeEscrow, releaseEscrow: pool.releaseEscrow,
    depositEscrow: pool.depositEscrow, shareEscrow: pool.shareEscrow, matcherContext: pool.matcherContext, dex: site.dex, vault: site.vault,
    quoteMint: site.quoteMint, tokenProgram: site.tokenProgram, core: site.core};
  const inputs = {pool, dex: site.dex, shareSupply: readMint(shareMint).supply, market: readMarket(marketAccount, site.core),
    portfolio: readPortfolio(portfolio, site.core), price: price && readPrice(price), mintRef: mintRef && readReference(mintRef)};
  return {curve, pool: {...c, record: pool, inputs, found: asFound(inputs, inputs.market)}};
}

/** What Core pays out: the free money, less what the locks leave of the initial margin of the open positions. */
export function withdrawable({capital, totalLockedMm, totalIm}) {
  const short = totalIm > totalLockedMm ? totalIm - totalLockedMm : 0n;
  return capital > short ? capital - short : 0n;
}
export const balance = account => (account ? readTokenAccount(account)?.amount ?? 0n : 0n);
const need = (value, message) => {
  if (value === null || value === undefined) throw new Error(message);
  return value;
};

async function portfolioOf(site, node, address, wallet) {
  const [account] = await node.load([need(address, 'this command needs a portfolio')]);
  const portfolio = need(readPortfolio(account, site.core), 'the portfolio is not one of this program');
  const markets = await node.load(portfolio.legs.map(leg => leg.market));
  const legs = portfolio.legs.map((leg, i) => {
    const {marketId: number, state} = readMarket(markets[i], site.core);
    return {...leg, number, state};
  }).sort((a, b) => (a.number < b.number ? -1 : 1));
  if (wallet && portfolio.owner !== wallet) throw new Error('the portfolio has another owner');
  return {...portfolio, legs};
}
/** Core refreshes a portfolio's positions; one in a resolved market has nothing left to refresh. */
function refresh(site, portfolio, legs) {
  const open = legs.filter(leg => leg.side !== 0 && leg.state !== 'resolved');
  return open.length ? [core.refreshPortfolio({core: site.core, dex: site.dex, portfolio, markets: open.map(leg => leg.market)})] : [];
}

/** Commands on a portfolio. Those that move money refresh the positions first, in the same transaction. */
const CORE_COMMANDS = {
  async withdraw(site, node, wallet, {portfolio, amount, destination}) {
    const found = await portfolioOf(site, node, portfolio, wallet);
    const {legs} = found;
    return [...refresh(site, portfolio, legs), core.withdrawCollateral({core: site.core, dex: site.dex, portfolio, owner: wallet,
      destination: destination ?? tokenAccountOf(wallet, site.quoteMint), mint: site.quoteMint, vault: site.vault, amount: amount ?? withdrawable(found),
      markets: legs.map(leg => leg.market)})];
  },
  /** The whole position in this coin's market, against its pool, at no worse than `limit`. */
  async close(site, node, wallet, {portfolio, limit}, {pool}) {
    const market = need(pool, 'the coin has no market').market;
    const {legs} = await portfolioOf(site, node, portfolio, wallet);
    const leg = need(legs.find(l => l.market === market && l.side !== 0), 'there is no position in this market');
    const buys = leg.side === 2;
    const orders = legs.map(({market: passed}) => ({market: passed, onlyReduces: passed === market, takerBuys: passed === market && buys,
      quantity: passed === market ? leg.rawBasis : 0n, limit: passed === market ? need(limit, 'a close needs a price limit') : 0n}));
    const own = await portfolioOf(site, node, pool.portfolio);
    return [...refresh(site, pool.portfolio, own.legs), ...refresh(site, portfolio, legs),
      core.tradeWithMatcher({core: site.core, dex: site.dex, taker: portfolio, takerOwner: wallet, maker: pool.portfolio,
        matcher: site.matcherProgram, context: pool.matcherContext, orders})];
  },
  async clear(site, node, wallet, {portfolio}, {pool}) {
    const {legs} = await portfolioOf(site, node, portfolio);
    const {market} = need(pool, 'the coin has no market');
    return [...refresh(site, portfolio, legs), core.clearPosition({core: site.core, market, portfolio})];
  },
  async claim(site, node, wallet, {portfolio}, {pool}) {
    const {market} = need(pool, 'the coin has no market');
    const {legs} = await portfolioOf(site, node, portfolio);
    const leg = need(legs.find(l => l.market === market), 'there is nothing to claim in this market');
    return [core.claimResolved({core: site.core, market, portfolio, place: leg.place})];
  },
  'wind-down': async (site, node, wallet, args, {pool}) => [core.startWindDown({core: site.core, market: need(pool, 'the coin has no market').market})],
  resolve: async (site, node, wallet, args, {pool}) => [core.resolveMarket({core: site.core, market: need(pool, 'the coin has no market').market})],
};

async function recordOf(site, node, kind, address) {
  const [account] = await node.load([address]);
  return need(readRecord(kind, account, site.wrapper), `there is no such ${kind}`);
}

/** Commands on a pool. `userQuote` and `userShares` are the wallet's two token accounts. */
const POOL_COMMANDS = {
  'request-redeem': async (site, node, wallet, {shares, held, minOut, maxForfeit, lot: number, nonce, flags, userQuote, userShares}, pool) => {
    const base = await node.rent(0);
    return [lp.requestRedeem(pool, {user: wallet, userQuote, userShares, shares: shares ?? held, minOut: minOut ?? 0n, flags: flags ?? 1,
      lot: number ?? 0, nonce: nonce ?? 0, maxForfeit: maxForfeit ?? (1n << 64n) - 1n, rentBase: base, rentPerByte: await node.rent(1) - base})];
  },
  /** The way into the pool of a newer release: run `request-redeem` with that release's site left, then this one. */
  'request-deposit': async (site, node, wallet, {amount, minOut, nonce, userQuote, userShares}, pool) => [lp.requestDeposit(pool,
    {user: wallet, userQuote, userShares, amount: need(amount, 'a deposit needs an amount'), minOut: need(minOut, 'a deposit needs a least number of shares'),
      nonce: nonce ?? 0, fund: await node.rent(208)})],
  execute: async (site, node, wallet, {nonce}, pool) => {
    const address = requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0);
    return [lp.executeRequest(pool, {payer: wallet, request: address, record: await recordOf(site, node, 'request', address)})];
  },
  cancel: async (site, node, wallet, {nonce}, pool) => {
    const address = requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0);
    return [lp.cancelRequest(pool, {caller: wallet, request: address, record: await recordOf(site, node, 'request', address)})];
  },
  collect: async (site, node, wallet, {nonce, userQuote, userShares}, pool) => [lp.collectRequest(pool,
    {owner: wallet, request: requestAddress(site.wrapper, pool.pool, wallet, nonce ?? 0), quoteAccount: userQuote, shareAccount: userShares})],
  'settle-fees': async (site, node, wallet, args, pool) => [lp.settleFees(pool)],
  'settle-locked': async (site, node, wallet, args, pool) =>
    [lp.settleLocked(pool, {payer: wallet, lockEpoch: pool.record.lockEpoch, fund: await node.rent(32)})],
  'collect-locked': async (site, node, wallet, {lot: number, userQuote}, pool) => {
    const {epoch} = await recordOf(site, node, 'lot', lotAddress(site.wrapper, pool.pool, wallet, number ?? 0));
    return [lp.collectLocked(pool, {holder: wallet, holderQuote: userQuote, epoch, lot: number ?? 0})];
  },
  redeem: async (site, node, wallet, {shares, held, minOut, userQuote, userShares}, pool) => [lp.redeemResolved(pool,
    {holder: wallet, holderShares: userShares, holderQuote: userQuote, shares: shares ?? held, minOut: minOut ?? 0n, flags: 1})],
};

export const COMMANDS = ['sell', 'reopen', ...Object.keys(CORE_COMMANDS), ...Object.keys(POOL_COMMANDS)];

/**
 * The instructions of `command`, to be signed by `wallet` alone. `args` holds what the command takes: `portfolio`,
 * `shares` (all of them when absent), `amount`, `minOut`, `limit`, `nonce`, `lot`, `maxForfeit`, `flags`, and the
 * token accounts `userQuote` and `userShares` where they are not the associated ones.
 */
export async function exitInstructions(site, node, wallet, command, args = {}) {
  if (!COMMANDS.includes(command)) throw new Error(`there is no command ${command}`);
  const found = await readSite(site, node);
  const userQuote = args.userQuote ?? tokenAccountOf(wallet, site.quoteMint);
  if (CORE_COMMANDS[command]) return CORE_COMMANDS[command](site, node, wallet, {destination: userQuote, ...args}, found);
  const curve = need(found.curve, 'the coin has no curve');
  const userShares = args.userShares ?? tokenAccountOf(wallet, curve.shareMint);
  const held = balance((await node.load([userShares]))[0]);
  if (command === 'reopen') return [reopen({curve: site.curve}, {mint: site.mint, epoch: site.epoch})];
  if (command === 'sell') {
    return [sell({curve: site.curve, quoteMint: site.quoteMint, tokenProgram: site.tokenProgram}, {mint: site.mint, epoch: site.epoch},
      {user: wallet, userShares, userQuote, shares: args.shares ?? held, minOut: args.minOut ?? 0n, acceptZero: false})];
  }
  const all = {...args, held, userQuote, userShares};
  if (found.released) return releasedInstructions(site, node, wallet, command, all, found.released.record, found.released.key);
  return POOL_COMMANDS[command](site, node, wallet, all, need(found.pool, 'the coin has no market'));
}
