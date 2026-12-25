// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The account of the pinned OracleAdapter.
import {fields, isRecord} from './records.mjs';

export const ADAPTER_SIZE = 464;
export const ADAPTER_MAGIC = 0x5044414f;
export const FEED = {custom: 0, pythV2: 1, chainlink: 2, switchboard: 3};
export const FLAG = {hasQuote: 1, pinFeedId: 2, pinQuoteFeedId: 4, hybrid: 8};

const ADAPTER = {pdaBump: ['u8', 4], feedType: ['u8', 5], quoteFeedType: ['u8', 6], flags: ['u8', 7], percProg: ['key', 8], market: ['key', 40],
  feedAccount: ['key', 72], maxFeedAge: ['u64', 104], maxConfBps: ['u64', 112], feedOwner: ['key', 120], feedId: ['key', 152],
  quoteFeed: ['key', 184], quoteFeedOwner: ['key', 216], quoteFeedId: ['key', 248], ewmaAlphaBps: ['u64', 280], average: ['u64', 288],
  ewmaMaxDevBps: ['u64', 296], movedAt: ['u64', 304], baseSeen: ['u64', 312], baseLive: ['u64', 320], baseId: ['u64', 328],
  basePrice: ['u64', 336], baseConf: ['u64', 344], baseTime: ['u64', 352], baseLookedAt: ['u64', 360], quoteSeen: ['u64', 368],
  quoteLive: ['u64', 376], quoteId: ['u64', 384], quotePrice: ['u64', 392], quoteConf: ['u64', 400], quoteTime: ['u64', 408],
  quoteLookedAt: ['u64', 416], dex: ['key', 424], marketId: ['u64', 456]};

export const LAYOUTS = {adapter: ADAPTER};

/** An adapter, or null when the account is none. */
export const readAdapter = (account, adapterProgram) =>
  (isRecord(account, adapterProgram, ADAPTER_SIZE, ADAPTER_MAGIC) ? fields(ADAPTER, account.data) : null);
