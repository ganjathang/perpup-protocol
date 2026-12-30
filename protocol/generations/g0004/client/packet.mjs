// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Whether a transaction of the client fits the cluster's packet, known before a node is asked.
import {compileLegacy, compileV0} from '../../../../client/lib/solana.mjs';
import {COMPUTE_BUDGET_PROGRAM} from './addresses.mjs';
import {pack} from './bytes.mjs';

/** The most bytes of a signed transaction: one signature ahead of the message. */
const PACKET_BYTES = 1232;
const SIGNATURE_BYTES = 65;
const NO_BLOCKHASH = '1'.repeat(32);

export const UNITS = 1_400_000;
export const computeLimit = units => ({programId: COMPUTE_BUDGET_PROGRAM, keys: [], data: pack(['u8', 2], ['u32', units])});
/** The code of a packet that no node is asked about. */
export const TOO_LARGE = 'too large';

/** Room for a priority fee, which a wallet or the sender may add: its instruction in the form that carries the price. */
export const priorityFee = microLamports => ({programId: COMPUTE_BUDGET_PROGRAM, keys: [], data: pack(['u8', 3], ['u64', microLamports])});

/**
 * Whether `instructions`, behind the compute limit and signed by `wallet` and `others` further keys, fit one packet: a
 * legacy message, or with `tables` a version 0 message that takes addresses from them.
 */
export function fits(instructions, wallet, others = 0, tables) {
  try {
    const all = [computeLimit(UNITS), ...instructions];
    const {message} = tables ? compileV0(all, wallet, NO_BLOCKHASH, tables) : compileLegacy(all, wallet, NO_BLOCKHASH);
    return message.length + SIGNATURE_BYTES + 64 * others <= PACKET_BYTES;
  } catch {
    return false;
  }
}

/**
 * The transactions that open a curve on a new price account, in the order to send them. `start` is the account's creation
 * and its `Init`, `opening` is `Open`, `mark` the mark of the coin's last market where one is due. The start and the
 * opening go in one transaction, with room for a priority fee, which holds for every route that the price program takes.
 * The mark goes with them where it fits, and alone before them where it does not. Where even start and opening do not fit,
 * they go one after the other. The new price account signs beside the wallet.
 */
export function openingTransactions(start, opening, wallet, mark = []) {
  const fit = instructions => fits([priorityFee(1n), ...instructions], wallet, 1);
  const together = [...start, ...opening];
  if (fit([...start, ...mark, ...opening])) return [[...start, ...mark, ...opening]];
  if (fit(together)) return [mark, together].filter(transaction => transaction.length);
  return [start, [...mark, ...opening]];
}
