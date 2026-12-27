// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The records of a pool's share accounting: the pool words that graduation leaves at zero, requests, lots
// and epoch ends, and their addresses. All 64-bit values are BigInt.
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {pack} from './bytes.mjs';
import {fields} from './records.mjs';
import {readPool} from './graduation.mjs';

const WORDS = {feeCarry: ['u64', 496], lockedShares: ['u64', 504], lockEpoch: ['u64', 512], treasuryAccrued: ['u64', 536], treasuryPaid: ['u64', 544],
  ownerlessAccrued: ['u64', 552], pendingDepositQuote: ['u64', 560], pendingRedeemShares: ['u64', 568], owedQuote: ['u64', 576], owedShares: ['u64', 584],
  settledUnpaid: ['u64', 608], treasuryHeld: ['u64', 624]};
const RECORDS = {
  request: {magic: 'PULPRQ02', size: 208, fields: {bump: ['u8', 8], kind: ['u8', 9], flags: ['u8', 10], state: ['u8', 11], nonce: ['u32', 12], pool: ['key', 16],
    user: ['key', 48], quoteAccount: ['key', 80], shareAccount: ['key', 112], amount: ['u64', 144], minOut: ['u64', 152], requestSlot: ['u64', 160],
    requestTime: ['i64', 168], lot: ['u32', 176], owedQuote: ['u64', 184], owedShares: ['u64', 192], maxForfeit: ['u64', 200]}},
  lot: {magic: 'PULOT001', size: 104, fields: {bump: ['u8', 8], used: ['u8', 9], number: ['u32', 12], epoch: ['u64', 16], pool: ['key', 24],
    holder: ['key', 56], start: ['u64', 88], lock: ['u64', 96]}},
  epochEnd: {magic: 'PULEND01', size: 32, fields: {epoch: ['u64', 8], shares: ['u64', 16], payment: ['u64', 24]}},
};
/** What the Wrapper reads of the price account and of the mint reference when it values a position. */
const PRICE = {price: ['u64', 73], publishTime: ['i64', 93], signedSlot: ['u64', 208], digest: ['bytes:24', 264]};
const REFERENCE = {armed: ['u8', 13], time: ['i64', 64], digest: ['bytes:24', 112], armedAt: ['i64', 136]};

export const readPrice = account => fields(PRICE, account.data);
export const readReference = account => fields(REFERENCE, account.data);

export const LAYOUTS = {words: WORDS, ...Object.fromEntries(Object.entries(RECORDS).map(([name, {fields: list}]) => [name, list]))};
/** Size and, for a record that a wallet has, the offset of its address. */
export const RECORD_SIZE = Object.fromEntries(Object.entries(RECORDS).map(([name, {size}]) => [name, size]));
export const RECORD_OWNER = {request: RECORDS.request.fields.user[1], lot: RECORDS.lot.fields.holder[1]};
export const REQUEST_KIND = {deposit: 0, redemption: 1};
export const REQUEST_STATE = {pending: 0, collectible: 3};

/** A pool record with its share accounting, or null when the account is none. */
export function readShares(account, wrapper) {
  const pool = readPool(account, wrapper);
  return pool && {...pool, ...fields(WORDS, account.data)};
}

/** A request, lot or epoch end of `wrapper`, or null when the account is none. */
export function readRecord(kind, account, wrapper) {
  const {magic, size, fields: list} = RECORDS[kind];
  if (account?.owner !== wrapper || account.data.length !== size || account.data.subarray(0, 8).toString('latin1') !== magic) return null;
  return fields(list, account.data);
}

const derive = (wrapper, tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], wrapper).address;
const key = value => pack(['key', value]);

export const requestAddress = (wrapper, pool, user, nonce) => derive(wrapper, 'lprq', key(pool), key(user), pack(['u32', nonce]));
export const lotAddress = (wrapper, pool, holder, number) => derive(wrapper, 'lot_', key(pool), key(holder), pack(['u32', number]));
export const epochEndAddress = (wrapper, pool, epoch) => derive(wrapper, 'lend', key(pool), pack(['u64', epoch]));
