// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// An offer whose pool has no share left gets a new curve: the Register's mark, the market record that
// carries it, and which step anyone can send next. Slot, record and epochs belong to the offer, so another offer of the
// same coin is not concerned. The layouts of the slot and the record are the released ones; the builders take the program
// from `platform`.
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {markResolved as releasedMark} from '../../g0003/client/instructions/register.mjs';
import {marketRecordAddress, slotAddress} from './addresses.mjs';
import {pack, unpack} from './bytes.mjs';
import {readonly, writable} from './instructions/metas.mjs';

export {open} from './instructions/curve.mjs';

export const OP = {markEmptied: 13};
/** The codes that are new here; the others are the released ones, but for those of `RETIRED`, which no instruction of this
 * line returns. */
export const ERRORS = {
  register: {1278: 'AlreadyEmptied'},
  curve: {1122: 'SupplyBelowTarget', 1169: 'AboveTheMaximum'},
  verifier: {1530: 'ShareMint', 1531: 'ShareSupply', 1532: 'LockedShares', 1533: 'PendingShares', 1534: 'OwedShares'},
};

export const RETIRED = {register: [1223, 1227, 1253, 1264, 1274], curve: [1158, 1161, 1170, 1199], verifier: [1343, 1345, 1395]};

const EMPTIED_AT = 12;
const MAX_EPOCH = 65535;
const NOBODY = '11111111111111111111111111111111';

/** Sent by anyone. It fits into one transaction with the opening of the next curve. */
export function markEmptied(register, {offer, epoch, verifier, release, market, pool, shareMint}) {
  return {
    programId: register,
    keys: [writable(slotAddress(register, offer)), writable(marketRecordAddress(register, offer, epoch)),
      ...[verifier, release, market, pool, shareMint].map(readonly)],
    data: pack(['u8', OP.markEmptied]),
  };
}

/** Sent by anyone once Core's market is resolved or gone. */
export const markResolved = (register, {offer, ...ended}) => releasedMark(register, {mint: offer, ...ended});

/** The `mint` of the released layouts of the slot and the record holds the offer here. */
const ofOffer = ({mint, ...record}) => ({offer: mint, ...record});

/** A market record. The released decoder refuses the byte of the mark, so it is taken out first. */
export function decodeMarketRecord(data) {
  const emptied = data[EMPTIED_AT];
  if (emptied > 1) throw new Error(`marketInstance: the emptied byte is ${emptied}`);
  const released = Buffer.from(data);
  if (released.length > EMPTIED_AT) released[EMPTIED_AT] = 0;
  return {...ofOffer(decodeAccount('marketInstance', released)), emptied};
}

/** An offer's slot. The released layout names a key in 32 bytes that are reserved here and always zero. */
export function decodeMintSlot(data) {
  const {recommended, ...slot} = decodeAccount('mintSlot', data);
  if (recommended !== NOBODY) throw new Error('mintSlot: the reserved bytes are not zero');
  return ofOffer(slot);
}

/** What of a pool's shares still exists: the pool record's data and its share mint's. */
export function sharesOfPool(pool, shareMint) {
  return {
    supply: unpack('u64', shareMint, 36), locked: unpack('u64', pool, 504),
    pendingRedeem: unpack('u64', pool, 568), owed: unpack('u64', pool, 584),
  };
}

export const hasNoShares = shares => shares.supply === 0n && shares.locked === 0n && shares.pendingRedeem === 0n && shares.owed === 0n;

/**
 * Whether the offer can get a new curve, and the step that anyone can send next.
 * `config` and `slot` are decoded records, `slot` null before the offer's first curve. With a held slot,
 * `holder` is the decoded funding curve. With a free one, `record` is the decoded record at
 * `slot.lastInstance`, `shares` what `sharesOfPool` reads of its pool, and `terminal` whether Core's
 * market of it is resolved or gone.
 * `next` is `open`, `markEmptied` (the opening fits into the same transaction), `markResolved` or null.
 */
export function newCurve({config, slot, holder, record, shares, terminal}) {
  const blocked = (reason, detail) => ({possible: false, next: null, reason, ...detail});
  if (config.head === NOBODY) return blocked('noRelease');
  if (slot === null) return {possible: true, next: 'open', epoch: 0};
  if (slot.lastEpoch === MAX_EPOCH) return blocked('lastEpoch');
  const epoch = slot.lastEpoch + 1;
  const ready = next => ({possible: true, next, epoch});
  if (slot.fundingCurve !== NOBODY) {
    // A curve bound to an older release is overtaken: the slot is taken from it.
    const overtaken = holder.headVersion !== 0n && holder.headVersion < config.headVersion;
    return overtaken ? ready('open') : blocked('curveOpen');
  }
  if (record.resolved === 1 || record.emptied === 1 || config.headVersion > slot.lastReleaseSeq) return ready('open');
  if (hasNoShares(shares)) return ready('markEmptied');
  if (terminal) return ready('markResolved');
  return blocked('shares', {shares});
}
