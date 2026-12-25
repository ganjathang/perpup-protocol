// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pinned OracleAdapter. Account lists follow upstream's `Oracles/Audit/`.
import {pack} from '../bytes.mjs';
import {payer, readonly, writable} from './metas.mjs';

export const ADAPTER_OP = {init: 0, crank: 1, record: 2};
/** Added to the format byte of `record` for the quote side. */
const QUOTE_SIDE = 4;

const instruction = (programId, keys, ...fields) => ({programId, data: pack(...fields), keys});

/** `quoteFeed` only with `args.hasQuote`. */
export const initAdapter = ({adapterProgram, adapter, authority, core, market, feed, quoteFeed, args}) => instruction(adapterProgram,
  [payer(adapter), readonly(authority), readonly(core), readonly(market), readonly(feed), ...(args.hasQuote ? [readonly(quoteFeed)] : [])],
  ['u8', ADAPTER_OP.init], ['u8', args.hasQuote], ['u8', args.feedType], ['u8', args.quoteFeedType], ['u64', args.maxFeedAge],
  ['u64', args.maxConfBps], ['key', args.feedId], ['key', args.quoteFeedId], ['u8', args.hybrid], ['u64', args.alphaBps],
  ['u64', args.maxDevBps]);

/** Reads one feed account into the adapter. `format` is a `FEED` number. */
export const recordPrice = ({adapterProgram, adapter, feed, format, quote}) =>
  instruction(adapterProgram, [writable(adapter), readonly(feed)], ['u8', ADAPTER_OP.record], ['u8', format + (quote ? QUOTE_SIDE : 0)]);

/** Moves the market's price one step toward what was recorded. */
export const refreshMarket = ({adapterProgram, adapter, market, authority, core}) =>
  instruction(adapterProgram, [readonly(adapter), writable(market), readonly(authority), readonly(core)], ['u8', ADAPTER_OP.crank]);
