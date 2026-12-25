// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pinned Core. `core` is its program address. Account lists follow upstream's `Core/Audit/`.
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, TOKEN_PROGRAM} from '../addresses.mjs';
import {pack} from '../bytes.mjs';
import {payer, readonly, signer, writable} from './metas.mjs';

export const OP = {initDex: 0, createMarket: 2, updateOracle: 4, initPortfolio: 5, depositCollateral: 6, withdrawCollateral: 7,
  depositInsurance: 8, withdrawInsurance: 9, refreshLeg: 10, trade: 11, liquidate: 12, clearDeadLeg: 13, startWindDown: 14, takeover: 15,
  resolveMarket: 16, claimResolved: 17, closeAccount: 19, claimReward: 21, setPortfolioMatcher: 22, tradeWithMatcher: 23,
  depositBuffer: 24, withdrawBuffer: 25, closeMarket: 26};

const instruction = (core, keys, ...fields) => ({programId: core, data: pack(...fields), keys});
const withAmount = (core, keys, op, amount) => instruction(core, keys, ['u8', op], ['u64', amount]);

export const initDex = ({core, dex, payer: from, mint, vault, allowFreeze}) =>
  instruction(core, [payer(dex), payer(from), readonly(mint), writable(vault), readonly(TOKEN_PROGRAM), readonly(SYSTEM_PROGRAM)],
    ['u8', OP.initDex], ['u8', allowFreeze ? 1 : 0]);

const TERM_NUMBERS = ['imBps', 'mmBps', 'liqFeeBps', 'tradeFeeBps', 'maxMoveBps', 'maxOi', 'maxStaleness', 'minMm', 'fundingCfg', 'maxFrontBps'];
const TERM_KEYS = ['rewardRecipient', 'insuranceAuth', 'bufferAuth', 'rentTo'];

export const createMarket = ({core, dex, market, mint, oracle, terms}) =>
  instruction(core, [writable(dex), payer(market), readonly(mint), readonly(oracle)], ['u8', OP.createMarket],
    ...TERM_NUMBERS.map(name => ['u64', terms[name]]), ...TERM_KEYS.map(name => ['key', terms[name]]));

export const updateOracle = ({core, market, oracle, price}) =>
  withAmount(core, [writable(market), signer(oracle)], OP.updateOracle, price);

export const initPortfolio = ({core, dex, portfolio, owner}) =>
  instruction(core, [readonly(dex), payer(portfolio), signer(owner)], ['u8', OP.initPortfolio]);

const tokenKeys = (dex, target, authority, account, mint, vault) =>
  [readonly(dex), writable(target), signer(authority), writable(account), readonly(mint), writable(vault), readonly(TOKEN_PROGRAM)];

const payIn = (op, goal) => request => withAmount(request.core,
  tokenKeys(request.dex, request[goal], request.payer, request.source, request.mint, request.vault), op, request.amount);
export const depositCollateral = payIn(OP.depositCollateral, 'portfolio');
export const depositInsurance = payIn(OP.depositInsurance, 'market');
export const depositBuffer = payIn(OP.depositBuffer, 'market');

const payOut = op => ({core, dex, market, authority, destination, mint, vault, amount}) =>
  withAmount(core, tokenKeys(dex, market, authority, destination, mint, vault), op, amount);
export const withdrawInsurance = payOut(OP.withdrawInsurance);
export const withdrawBuffer = payOut(OP.withdrawBuffer);
/** An amount of 0 takes all that the pot holds. */
export const claimReward = payOut(OP.claimReward);

/** `markets`: those in which the portfolio has a position, in ascending market number. */
export const withdrawCollateral = ({core, dex, portfolio, owner, destination, mint, vault, amount, markets}) =>
  withAmount(core, [...tokenKeys(dex, portfolio, owner, destination, mint, vault), ...markets.map(readonly)], OP.withdrawCollateral, amount);

const walk = op => ({core, dex, portfolio, markets}) =>
  instruction(core, [readonly(dex), writable(portfolio), ...markets.map(writable)], ['u8', op]);
export const refreshPortfolio = walk(OP.refreshLeg);
export const liquidate = walk(OP.liquidate);

/**
 * `orders`: one for every market that is traded or in which one of the two has a position, in ascending market number.
 * A price of 0 is the mark; a quantity of 0 only passes the market.
 */
export const trade = ({core, dex, buyer, seller, buyerOwner, sellerOwner, orders}) => instruction(core,
  [readonly(dex), writable(buyer), writable(seller), signer(buyerOwner), signer(sellerOwner), ...orders.map(order => writable(order.market))],
  ['u8', OP.trade], ...orders.flatMap(order => [['u8', order.buyerOnlyReduces ? 1 : 0], ['u8', order.sellerOnlyReduces ? 1 : 0],
    ['u64', order.quantity], ['u64', order.price]]));

/** `markets`: every market in which one of the two has a position, with the quantity asked there; all but one are 0. */
export const takeover = ({core, dex, loser, taker, takerOwner, markets}) => instruction(core,
  [readonly(dex), writable(loser), writable(taker), signer(takerOwner), ...markets.map(entry => writable(entry.market))],
  ['u8', OP.takeover], ...markets.map(entry => ['u64', entry.quantity]));

export const clearPosition = ({core, market, portfolio}) =>
  instruction(core, [writable(market), writable(portfolio)], ['u8', OP.clearDeadLeg]);
export const startWindDown = ({core, market}) => instruction(core, [writable(market)], ['u8', OP.startWindDown]);
export const resolveMarket = ({core, market}) => instruction(core, [writable(market)], ['u8', OP.resolveMarket]);
/** `place`: where the position stands in the portfolio. */
export const claimResolved = ({core, market, portfolio, place}) =>
  instruction(core, [writable(market), writable(portfolio)], ['u8', OP.claimResolved], ['u8', place]);
export const closePortfolio = ({core, portfolio, owner}) =>
  instruction(core, [writable(portfolio), payer(owner)], ['u8', OP.closeAccount]);
export const closeMarket = ({core, market, rentTo}) =>
  instruction(core, [writable(market), writable(rentTo)], ['u8', OP.closeMarket]);
/** The System program as `context` names no matcher. */
export const setMatcher = ({core, portfolio, owner, context}) =>
  instruction(core, [writable(portfolio), signer(owner), readonly(context)], ['u8', OP.setPortfolioMatcher]);

/**
 * Op 23. `context` is the matcher account that the maker's portfolio names, `matcher` the program that owns it.
 * `orders`: as for `trade`, with the taker's side, the largest quantity and a limit price for every passed market.
 */
export const tradeWithMatcher = ({core, dex, taker, takerOwner, maker, matcher, context, orders}) => instruction(core,
  [readonly(dex), writable(taker), signer(takerOwner), writable(maker), readonly(matcher), writable(context),
    readonly(INSTRUCTIONS_SYSVAR), ...orders.map(order => writable(order.market))],
  ['u8', OP.tradeWithMatcher], ...orders.flatMap(order => [['u8', order.onlyReduces ? 1 : 0], ['u8', order.takerBuys ? 1 : 0],
    ['u64', order.quantity], ['u64', order.limit]]));
