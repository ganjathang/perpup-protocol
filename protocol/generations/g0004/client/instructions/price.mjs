// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pool price program. Data and account lists as `sources/price/PerpUpG0004/Price/Program.lean`
// states them.
import {pack, unpack} from '../bytes.mjs';
import {payer, readonly, writable} from './metas.mjs';

export const PRICE_OP = {init: 0, initHop: 1, refresh: 2, refreshHop: 3, initPyth: 4, refreshPyth: 5};
/** The venue of a pool, as the price account keeps it at 233 and 234. */
export const VENUE = {raydiumV4: 0, raydiumCpmm: 1};
/** Where each venue's pool names its two vaults and its LP mint; for CPMM "coin" and "pc" are tokens 0 and 1. */
const POOL = {
  [VENUE.raydiumV4]: {size: 752, coinVault: 336, pcVault: 368, lpMint: 464},
  [VENUE.raydiumCpmm]: {size: 637, coinVault: 72, pcVault: 104, lpMint: 136},
};

/** The accounts of one pool `{address, venue, data}` in the order the program takes them, or null when the data is no
 * pool of the venue. */
export function poolAccounts({address, venue, data}) {
  const layout = POOL[venue];
  if (!layout || data.length !== layout.size) return null;
  return [address, ...[layout.coinVault, layout.pcVault, layout.lpMint].map(at => unpack('key', data, at))];
}

const listed = pool => {
  const accounts = poolAccounts(pool);
  if (!accounts) throw new Error(`${pool.address} is no pool of venue ${pool.venue}`);
  return accounts.map(readonly);
};

/**
 * `Init` of one pool against USDC, or with `hop` (wSOL / USDC) `InitHop`. `price` is a new account of 304 bytes owned
 * by the program, and signs. `sampling` is fixed for good.
 */
export const initPrice = ({priceProgram, price, pool, hop, baseMint, unit, sampling}) => ({
  programId: priceProgram,
  keys: [payer(price), ...listed(pool), readonly(baseMint), ...(hop ? listed(hop) : [])],
  data: pack(['u8', hop ? PRICE_OP.initHop : PRICE_OP.init], ['i8', unit], ['u8', pool.venue], ['u8', hop?.venue ?? 0],
    ['bytes:4', [0, 0, 0, 0]], ...['restSlots', 'restSeconds', 'gapSlots', 'capBps', 'nMin', 'nInit', 'confFloorBps', 'confCapBps']
      .map(name => ['u16', sampling[name]])),
});

/** `Refresh` of one pool, or with `hop` `RefreshHop`. Anyone may send it. */
export const refreshPrice = ({priceProgram, price, pool, hop}) => ({
  programId: priceProgram,
  keys: [writable(price), ...listed(pool), ...(hop ? listed(hop) : [])],
  data: pack(['u8', hop ? PRICE_OP.refreshHop : PRICE_OP.refresh]),
});

export const refreshPyth = ({priceProgram, price, source}) =>
  ({programId: priceProgram, keys: [writable(price), readonly(source)], data: pack(['u8', PRICE_OP.refreshPyth])});
