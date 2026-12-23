// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pinned Core and Adapter that a keeper sends for a market. `c` is a `poolContext`.
import {pack} from '../bytes.mjs';
import {readonly, signer, writable} from './metas.mjs';

const NO_FUNDING = 0;
const MATCHER_COUNT = 1;
/**
 * Kinds of fill: both sides open, both close, or whatever each side holds is netted first and the rest is handed over.
 * `closing` also works in wind-down and on an old mark. In it Core's side byte names the side that is closed.
 */
export const FILL_MODE = {opening: 0, closing: 1, handOver: 4};

/** Moves the market's own price one step toward the price account (section 9.5). Core allows one per slot. */
export const refreshMarket = c => ({programId: c.adapterProgram, data: pack(['u8', 1]),
  keys: [readonly(c.adapter), writable(c.market), readonly(c.price), readonly(c.oracleAuthority), readonly(c.core)]});

/** Settles a portfolio with a position at the market's own price. */
export const refreshPortfolio = (c, portfolio) => ({programId: c.core, data: pack(['u8', 10], ['u8', NO_FUNDING]),
  keys: [writable(c.dex), writable(c.market), writable(portfolio)]});

/** A fill against the pool. `limit` is the worst price the trader takes. */
export const trade = (c, {trader, portfolio, mode, isBuy, quantity, limit}) => ({programId: c.core,
  data: pack(['u8', 23], ['u8', MATCHER_COUNT], ['u8', mode], ['u8', (mode === FILL_MODE.closing ? !isBuy : isBuy) ? 1 : 0], ['u64', quantity], ['u64', limit]),
  keys: [writable(c.dex), writable(portfolio), signer(trader), writable(c.portfolio), readonly(c.matcherProgram), writable(c.matcherCtx), writable(c.market), readonly(c.price)]});
