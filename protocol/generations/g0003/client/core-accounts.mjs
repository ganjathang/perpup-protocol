// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The fields of Core's market and portfolio this project reads, at the offsets of the pinned Core.
import {pack, unpack} from './bytes.mjs';

const MARKET_SIZE = 464;
const MARKET_MAGIC = 0x50544b4d;
const CLOSED_MAGIC = 0x44454144;
const MARKET = {maxFrontBps: ['u16', 6], marketId: ['u64', 8], dex: ['key', 16], mark: ['u64', 80], lastOracleSlot: ['u64', 88], maxStaleness: ['u64', 112], imBps: ['u64', 128], mmBps: ['u64', 136], liqFeeBps: ['u64', 144], tradeFeeBps: ['u64', 152], maxMoveBps: ['u64', 160], realizedProfit: ['u64', 176], insurance: ['u64', 184], openProfit: ['u64', 192],
  oiLong: ['u64', 208], oiShort: ['u64', 216], rawLong: ['u64', 224], rawShort: ['u64', 232],
  kLong: ['u64', 256], kShort: ['u64', 264], resolvedShare: ['u64', 272], resolvedOf: ['u64', 280], activeLegs: ['u64', 288], minMm: ['u64', 296], reward: ['u64', 304], fundingConfig: ['u64', 344], fronted: ['u64', 360], buffer: ['u64', 400], badDebtPaid: ['u64', 456]};
const STATUS_AT = 4;
const STATES = ['active', 'windDown', 'resolved'];

export const PORTFOLIO_SIZE = 976;
const PORTFOLIO_MAGIC = 0x4f4c4650;
const PORTFOLIO = {lockedMargin: ['u64', 16], dex: ['key', 24], owner: ['key', 56], capital: ['u64', 88], initialMargin: ['u64', 104], matcherCtx: ['key', 112]};
const [LEGS_AT, LEG_SIZE, LEG_COUNT] = [144, 104, 8];
const LEG = {side: ['u8', 1], bankrupt: ['u8', 2], postOracle: ['u8', 3], market: ['key', 16], quantity: ['u64', 48], entryK: ['u64', 56], profit: ['u64', 64],
  mm: ['u64', 72], im: ['u64', 80], refreshSlot: ['u64', 88], lockedMm: ['u64', 96]};
export const SIDE = {none: 0, long: 1, short: 2};

const fields = (layout, data, base = 0) => Object.fromEntries(Object.entries(layout).map(([name, [type, at]]) => [name, unpack(type, data, base + at)]));

/** Where the fields are, for whoever writes accounts in a simulation. */
export const LAYOUTS = {market: MARKET, portfolio: PORTFOLIO, leg: LEG, legsAt: LEGS_AT, legSize: LEG_SIZE, legCount: LEG_COUNT, statusAt: STATUS_AT, states: STATES};

/**
 * The state of a market by the one rule of section 11.10: `active`, `windDown`, `resolved`, `gone`
 * when its account was closed or belongs to somebody else, or `malformed`, which is none of them and
 * never counts as an end. Only the first three have the fields of a market.
 */
export function readMarket(account, core) {
  if (account?.owner !== core) return {state: 'gone'};
  const {data} = account;
  if (data.length < 4) return {state: 'malformed'};
  const magic = data.readUInt32LE(0);
  if (magic === CLOSED_MAGIC) return {state: 'gone'};
  const state = magic === MARKET_MAGIC && data.length === MARKET_SIZE ? STATES[data[STATUS_AT]] : undefined;
  return state ? {state, ...fields(MARKET, data)} : {state: 'malformed'};
}
/** The four fields that decide whether Core counts a market as empty (section 9.5). */
export const isEmpty = ({oiLong, oiShort, rawLong, rawShort}) => (oiLong | oiShort | rawLong | rawShort) === 0n;
/** Whether the market has ended in one of the three forms of section 13.2. */
export const isTerminal = ({state}) => state === 'resolved' || state === 'gone';

/** What every portfolio of a DEX has in common, for a list of them. */
export const portfoliosOf = dex => ({size: PORTFOLIO_SIZE, holds: [[0, pack(['u32', PORTFOLIO_MAGIC])], [PORTFOLIO.dex[1], pack(['key', dex])]]});

/** A portfolio with its active legs, or null when the account is none. */
export function readPortfolio(account, core) {
  if (account?.owner !== core || account.data.length !== PORTFOLIO_SIZE || account.data.readUInt32LE(0) !== PORTFOLIO_MAGIC) return null;
  const legs = Array.from({length: LEG_COUNT}, (_, i) => LEGS_AT + i * LEG_SIZE).filter(at => account.data[at] !== 0).map(at => fields(LEG, account.data, at));
  return {...fields(PORTFOLIO, account.data), legs};
}
/** A leg with a side or a quantity; without both it only holds profit that is still owed. */
export const isOpen = ({side, quantity}) => side !== SIDE.none || quantity !== 0n;

const ADAPTER_SIZE = 312;
const ADAPTER_MAGIC = 0x5044414f;
const ADAPTER = {maxPriceAge: ['u64', 104], maxConfBps: ['u64', 112], fundingBps: ['u64', 120]};
/** The limits an Adapter applies to its price account, or null when the account is no Adapter. */
export function readAdapter(account, adapterProgram) {
  if (account?.owner !== adapterProgram || account.data.length !== ADAPTER_SIZE || account.data.readUInt32LE(0) !== ADAPTER_MAGIC) return null;
  return fields(ADAPTER, account.data);
}
