// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Instructions of the pinned Core that end somebody's position or pay what is owed. Anyone may send them.
// `c` is a `poolContext`; `others` are the further markets of the portfolios involved, which Core reads
// to see that every position was refreshed in this slot.
import {pack} from '../bytes.mjs';
import {readonly, signer, writable} from './metas.mjs';

const PROBE_BANKRUPT = 2;
const [INTO_BUFFER, INTO_RECEIVER] = [0, 1];
const core = (c, keys, ...fields) => ({programId: c.core, keys, data: pack(...fields)});
const place = (c, owner) => [writable(c.dex), writable(c.market), writable(owner)];
const fees = (c, feeAccount) => [writable(feeAccount), readonly(c.quoteMint), writable(c.vault), readonly(c.tokenProgram)];

/** Marks a position whose loss is not covered, so that another one of the owner can be ended in this slot. */
export const probeBankrupt = (c, owner) => core(c, place(c, owner), ['u8', 10], ['u8', PROBE_BANKRUPT]);

/** Moves `quantity` of the position, or all of it for 0, into the portfolio of the receiver. The fee goes to `feeAccount`. */
export const takeOver = (c, {owner, receiver, receiverOwner, feeAccount, quantity, others}) => core(c,
  [...place(c, owner), ...fees(c, feeAccount), writable(receiver), signer(receiverOwner), ...others.map(readonly)], ['u8', 12], ['u8', INTO_RECEIVER], ['u64', quantity]);

/** Closes a whole position whose loss is not covered. The market's buffer pays, and the other side is reduced with it. */
export const closeBankrupt = (c, {owner, feeAccount, others}) => core(c, [...place(c, owner), ...fees(c, feeAccount), ...others.map(readonly)], ['u8', 12], ['u8', INTO_BUFFER], ['u64', 0n]);

/** Removes a position of which nothing is open, or any position in wind-down. */
export const clearPosition = (c, {owner, others}) => core(c, [...place(c, owner), ...others.map(readonly)], ['u8', 13]);

/** Ends a market in wind-down after its last position was cleared. From then on profits are claimed. */
export const resolveMarket = c => core(c, [writable(c.dex), writable(c.market)], ['u8', 16]);

/** Pays the share of a profit that a resolved market has for it. */
export const claimResolved = (c, owner) => core(c, place(c, owner), ['u8', 17]);

/** Puts a market into wind-down. Core takes it from anyone once the last refresh is more than `maxStaleness` slots old. */
export const startWindDown = (c, caller) => core(c, [writable(c.market), signer(caller)], ['u8', 14]);

/** Closes the account of a resolved market that owes nothing more; its lamports go to `to`. */
export const closeMarket = (c, {caller, to}) => core(c, [writable(c.market), signer(caller), writable(to)], ['u8', 19]);
