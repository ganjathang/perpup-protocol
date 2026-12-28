// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The accounts of the pinned Core, at the offsets that `sources/interface` takes from upstream.
import {pack} from './bytes.mjs';
import {fields, isRecord} from './records.mjs';

export const MAGIC = {dex: 0x58454450, market: 0x50544b4d, portfolio: 0x4f4c4650, closed: 0x44454144};
export const SIZE = {dex: 80, market: 456, portfolio: 904, portfolioHeader: 136, leg: 96};
export const LEG_COUNT = 8;
export const STATUS = {active: 0, windDown: 1, resolved: 2, tombstoned: 3};
export const SIDE = {none: 0, long: 1, short: 2};

const DEX = {vaultBump: ['u8', 4], decimals: ['u8', 5], allowFreeze: ['u8', 6], reserved: ['u8', 7], quoteMint: ['key', 8],
  vaultPda: ['key', 40], nextMarketId: ['u64', 72]};
const MARKET = {status: ['u8', 4], reserved: ['u8', 5], maxFrontBps: ['u16', 6], marketId: ['u64', 8], dex: ['key', 16],
  oracleAuth: ['key', 48], rewardRecipient: ['key', 80], insuranceAuth: ['key', 112], bufferAuth: ['key', 144], rentTo: ['key', 176],
  imBps: ['u64', 208], mmBps: ['u64', 216], liqFeeBps: ['u64', 224], tradeFeeBps: ['u64', 232], maxMoveBps: ['u64', 240],
  maxOi: ['u64', 248], minMm: ['u64', 256], maxStaleness: ['u64', 264], fundingCfg: ['u64', 272], markPrice: ['u64', 280],
  lastOracleSlot: ['u64', 288], premiumEwma: ['u64', 296], kLong: ['u64', 304], kShort: ['u64', 312], oiLong: ['u64', 320],
  oiShort: ['u64', 328], rawBasisLong: ['u64', 336], rawBasisShort: ['u64', 344], activeLegs: ['u64', 352],
  realizedPool: ['u64', 360], insurance: ['u64', 368], totalPosPnl: ['u64', 376], insFronted: ['u64', 384], buffer: ['u64', 392],
  rewardAccrued: ['u64', 400], resolvedNum: ['u64', 408], resolvedDen: ['u64', 416], remLong: ['u64', 424], remShort: ['u64', 432],
  premiumSlot: ['u64', 440], fundingOwed: ['u64', 448]};
const PORTFOLIO = {reserved: ['u32', 4], dex: ['key', 8], owner: ['key', 40], matcherCtx: ['key', 72], capital: ['u64', 104],
  totalLockedMm: ['u64', 112], totalMm: ['u64', 120], totalIm: ['u64', 128]};
const LEG = {active: ['u8', 0], side: ['u8', 1], reserved: ['u16', 2], reserved2: ['u32', 4], marketId: ['u64', 8], market: ['key', 16],
  rawBasis: ['u64', 48], entryK: ['u64', 56], posPnl: ['u64', 64], cachedMm: ['u64', 72], cachedIm: ['u64', 80], lockedMm: ['u64', 88]};

/** Where the fields are, for whoever reads or writes accounts elsewhere. */
export const LAYOUTS = {dex: DEX, market: MARKET, portfolio: PORTFOLIO, leg: LEG};

const STATES = Object.keys(STATUS);

/** A dex, or null when the account is none. */
export const readDex = (account, core) => (isRecord(account, core, SIZE.dex, MAGIC.dex) ? fields(DEX, account.data) : null);

/**
 * The state of a market: `active`, `windDown`, `resolved` or `tombstoned` by its status byte, `gone` when its account was
 * closed or belongs to somebody else, or `malformed`, which never counts as an end. Only the first four have fields.
 */
export function readMarket(account, core) {
  if (account?.owner !== core) return {state: 'gone'};
  const {data} = account;
  if (data.length >= 4 && data.readUInt32LE(0) === MAGIC.closed) return {state: 'gone'};
  const state = isRecord(account, core, SIZE.market, MAGIC.market) ? STATES[data[MARKET.status[1]]] : undefined;
  return state ? {state, ...fields(MARKET, data)} : {state: 'malformed'};
}
/**
 * Whether a position can be opened in the market in `slot`: it is active and its price is young. Otherwise Core tells a
 * matcher that the price is old.
 */
export const takesOpenings = ({state, markPrice, lastOracleSlot, maxStaleness}, slot) =>
  state === 'active' && markPrice !== 0n && slot - lastOracleSlot <= maxStaleness;

/** Whether nobody holds anything in the market. */
export const isEmpty = ({oiLong, oiShort, rawBasisLong, rawBasisShort, activeLegs}) =>
  (oiLong | oiShort | rawBasisLong | rawBasisShort | activeLegs) === 0n;

/** What every portfolio of a DEX has in common, for a list of them. */
export const portfoliosOf = dex => ({size: SIZE.portfolio, holds: [[0, pack(['u32', MAGIC.portfolio])], [PORTFOLIO.dex[1], pack(['key', dex])]]});

/** A portfolio with its positions, each with its place, or null when the account is none. */
export function readPortfolio(account, core) {
  if (!isRecord(account, core, SIZE.portfolio, MAGIC.portfolio)) return null;
  const legs = Array.from({length: LEG_COUNT}, (_, place) => ({place, ...fields(LEG, account.data, SIZE.portfolioHeader + place * SIZE.leg)}))
    .filter(leg => leg.active !== 0);
  return {...fields(PORTFOLIO, account.data), legs};
}
