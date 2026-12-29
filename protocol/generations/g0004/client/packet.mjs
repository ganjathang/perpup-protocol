// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Whether a transaction of the client fits the cluster's packet, known before a node is asked.
import {compileLegacy} from '../../../../client/lib/solana.mjs';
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

/** Whether `instructions`, behind the compute limit and signed by `wallet` alone, fit one packet. */
export function fits(instructions, wallet) {
  try {
    return compileLegacy([computeLimit(UNITS), ...instructions], wallet, NO_BLOCKHASH).message.length + SIGNATURE_BYTES <= PACKET_BYTES;
  } catch {
    return false;
  }
}
