// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Account layouts of the contract, section 5, and their strict decoders: exact length, magic, and
// zero in every reserved byte.
import {createHash} from 'node:crypto';
import {isKey, pack, sizeOf, unpack} from './bytes.mjs';

/** `[field, type]` in byte order after the 8-byte magic; the offsets follow from the sizes. */
const LAYOUTS = {
  config: {magic: 'PUREGCF3', size: 256, fields: [
    ['bump', 'u8'], ['pendingOperatorSet', 'u8'], ['reserved0', 'zero:6'], ['operator', 'key'], ['pendingOperator', 'key'], ['pendingOperatorExpiry', 'i64'],
    ['head', 'key'], ['headVersion', 'u64'], ['nextSequence', 'u64'], ['pendingRelease', 'key'], ['paramsVersion', 'u64'], ['curveTarget', 'u64'],
    ['curveFeeBps', 'u64'], ['noticeSeconds', 'u64'], ['reserved1', 'zero:56']]},
  release: {magic: 'PUREL004', size: 544, fields: [
    ['sequence', 'u64'], ['handoverIface', 'u16'], ['verifierIface', 'u16'], ['evidenceTimeOffset', 'u16'], ['evidenceSlotOffset', 'u16'], ['bump', 'u8'],
    ['status', 'u8'], ['componentCount', 'u8'], ['reserved0', 'zero:1'], ['evidenceMinSize', 'u32'], ['predecessor', 'key'], ['wrapper', 'key'],
    ['verifier', 'key'], ['feedProgram', 'key'], ['quoteMint', 'key'], ['tokenProgram', 'key'], ['vault', 'key'], ['preState', 'key'],
    ['component0', 'key'], ['component1', 'key'], ['component2', 'key'], ['component3', 'key'], ['policy', 'bytes:32'], ['manifest', 'bytes:32'],
    ['qualification', 'bytes:32'], ['schemaId', 'u64'], ['proposedAt', 'i64'], ['eligibleAt', 'i64'], ['activatedSlot', 'u64']]},
  mintSlot: {magic: 'PUMSLOT3', size: 160, fields: [
    ['bump', 'u8'], ['instanceBump', 'u8'], ['lastEpoch', 'u16'], ['committed', 'u32'], ['mint', 'key'], ['fundingCurve', 'key'], ['lastInstance', 'key'],
    ['recommended', 'key'], ['lastReleaseSeq', 'u64'], ['reserved0', 'zero:8']]},
  marketInstance: {magic: 'PUMKTI03', size: 320, fields: [
    ['bump', 'u8'], ['resolved', 'u8'], ['epoch', 'u16'], ['reserved0', 'zero:4'], ['mint', 'key'], ['release', 'key'], ['market', 'key'], ['aux', 'key'],
    ['pool', 'key'], ['shareMint', 'key'], ['evidence', 'key'], ['curve', 'key'], ['releaseSeq', 'u64'], ['committedSlot', 'u64'], ['resolvedSlot', 'u64'],
    ['unitId', 'u64'], ['reserved1', 'zero:16']]},
  curve: {magic: 'PUCURVE7', size: 576, fields: [
    ['phase', 'u8'], ['bump', 'u8'], ['reopened', 'u8'], ['overtaken', 'u8'], ['epoch', 'u16'], ['resetNonce', 'u16'], ['mint', 'key'], ['shareMint', 'key'],
    ['escrow', 'key'], ['feeEscrow', 'key'], ['payer', 'key'], ['target', 'u64'], ['virtualQuote', 'u64'], ['virtualShares', 'u64'], ['reserve', 'u64'],
    ['feeBps', 'u64'], ['termsVersion', 'u64'], ['openedAt', 'i64'], ['frozenAt', 'i64'], ['graduatedAt', 'i64'], ['feeAccrued', 'u64'],
    ['ownerlessAccrued', 'u64'], ['feeHeld', 'u64'], ['ownerlessHeld', 'u64'], ['paidFees', 'u64'], ['paidOwnerless', 'u64'], ['paidDonations', 'u64'],
    ['bufferPaid', 'u64'], ['reserveReceiver', 'key'], ['pool', 'key'], ['release', 'key'], ['evidenceCommitment', 'bytes:32'],
    ['preStateCommitment', 'bytes:32'], ['vaultBefore', 'u64'], ['supply', 'u64'], ['escrowAfter', 'u64'], ['headVersion', 'u64'], ['market', 'key'],
    ['reserved1', 'zero:8'], ['bufferReceiver', 'key']]},
  observation: {magic: 'PUEVID06', size: 192, fields: [
    ['mint', 'key'], ['pool', 'key'], ['peerPool', 'key'], ['venue', 'u16'], ['peerVenue', 'u16'], ['baseDecimals', 'u8'], ['quoteDecimals', 'u8'],
    ['unit', 'i8'], ['bump', 'u8'], ['price', 'u64'], ['conf', 'u64'], ['depth', 'u64'], ['observedSlot', 'u64'], ['observedTime', 'i64'],
    ['signedSlot', 'u64'], ['signerMask', 'u8'], ['flags', 'u8'], ['reserved0', 'zero:6'], ['pairDigest', 'bytes:24']]},
  mintRef: {magic: 'PUMREF02', size: 224, fields: [
    ['bump', 'u8'], ['hasHistory', 'u8'], ['refUnit', 'i8'], ['selValid', 'u8'], ['selUnit', 'i8'], ['armed', 'u8'], ['candUnit', 'i8'], ['flags', 'u8'],
    ['mint', 'key'], ['refPrice', 'u64'], ['refConf', 'u64'], ['refTime', 'i64'], ['refPostedSlot', 'u64'], ['refObservedSlot', 'u64'], ['refSignedSlot', 'u64'],
    ['depthA', 'u64'], ['depthB', 'u64'], ['refDigest', 'bytes:24'], ['armedAt', 'i64'], ['candPrice', 'u64'], ['candTime', 'i64'], ['candDigest', 'bytes:24'],
    ['venueA', 'u16'], ['venueB', 'u16'], ['candSignedSlot', 'u64'], ['armedRefTime', 'i64'], ['candPostedSlot', 'u64'], ['reserved0', 'zero:12']]},
  // The first 134 bytes are the public PriceUpdateV2 layout, which other programs read.
  price: {magic: createHash('sha256').update('account:PriceUpdateV2').digest().subarray(0, 8), size: 304, fields: [
    ['authority', 'key'], ['verification', 'u8'], ['feedId', 'key'], ['price', 'i64'], ['conf', 'u64'], ['exponent', 'i32'], ['publishTime', 'i64'],
    ['previousPublishTime', 'i64'], ['emaPrice', 'i64'], ['emaConf', 'u64'], ['postedSlot', 'u64'], ['reserved0', 'zero:3'], ['mintRef', 'key'],
    ['reserved1', 'zero:32'], ['observedSlot', 'u64'], ['signedSlot', 'u64'], ['depthA', 'u64'], ['depthB', 'u64'], ['unit', 'i8'], ['bump', 'u8'],
    ['venueA', 'u16'], ['venueB', 'u16'], ['flags', 'u8'], ['reserved2', 'zero:25'], ['digest', 'bytes:24'], ['layoutVersion', 'u16'], ['reserved3', 'zero:14']]},
  pool: {magic: 'PUPOOL02', size: 640, fields: [
    ['bump', 'u8'], ['rewardBump', 'u8'], ['unit', 'i8'], ['bufferRecorded', 'u8'], ['epoch', 'u16'], ['reserved0', 'zero:2'], ['mint', 'key'], ['curve', 'key'],
    ['shareMint', 'key'], ['market', 'key'], ['portfolio', 'key'], ['matcherCtx', 'key'], ['adapter', 'key'], ['price', 'key'], ['mintRef', 'key'],
    ['feeEscrow', 'key'], ['releaseEscrow', 'key'], ['depositEscrow', 'key'], ['shareEscrow', 'key'], ['release', 'key'], ['marketId', 'u64'],
    ['migrationPrice', 'u64'], ['migrationDepth', 'u64'], ['bufferSeed', 'u64'], ['feeCarry', 'u64'], ['lockedShares', 'u64'], ['lockEpoch', 'u64'],
    ['matcherVersion', 'u32'], ['reserved1', 'zero:4'], ['lastRiskBase', 'u64'], ['treasuryAccrued', 'u64'], ['treasuryPaid', 'u64'],
    ['ownerlessAccrued', 'u64'], ['pendingDepositQuote', 'u64'], ['pendingRedeemShares', 'u64'], ['owedQuote', 'u64'], ['owedShares', 'u64'],
    ['bufferReturned', 'u64'], ['graduatedSlot', 'u64'], ['settledUnpaid', 'u64'], ['bufferInconsistent', 'u8'], ['reserved2', 'zero:7'],
    ['treasuryHeld', 'u64'], ['reserved3', 'zero:8']]},
  lpRequest: {magic: 'PULPRQ02', size: 208, fields: [
    ['bump', 'u8'], ['kind', 'u8'], ['flags', 'u8'], ['state', 'u8'], ['nonce', 'u32'], ['pool', 'key'], ['user', 'key'], ['quoteAccount', 'key'],
    ['shareAccount', 'key'], ['amount', 'u64'], ['minOut', 'u64'], ['requestSlot', 'u64'], ['requestTime', 'i64'], ['lot', 'u32'], ['reserved0', 'zero:4'],
    ['owedQuote', 'u64'], ['owedShares', 'u64'], ['maxForfeit', 'u64']]},
  // With `lock` zero the lot is only reserved, and `start` holds the nonce of its request.
  lot: {magic: 'PULOT001', size: 104, fields: [
    ['bump', 'u8'], ['used', 'u8'], ['reserved0', 'zero:2'], ['number', 'u32'], ['epoch', 'u64'], ['pool', 'key'], ['holder', 'key'], ['start', 'u64'], ['lock', 'u64']]},
  epochEnd: {magic: 'PULEND01', size: 32, fields: [['epoch', 'u64'], ['shares', 'u64'], ['payment', 'u64']]},
};
/** Values of `kind` and `state` of a request. */
export const REQUEST_KIND = {deposit: 0, redemption: 1};
export const REQUEST_STATE = {pending: 0, collectible: 3};

/** `problem` is missing, owner, size, magic or reserved; the programs answer them with different codes. */
export class AccountError extends Error {
  constructor(problem, message) { super(message); this.problem = problem; }
}

/** Decodes account data of a kind of `LAYOUTS`; reserved bytes are checked and left out. */
export function decodeAccount(kind, data) {
  const {magic, size, fields} = LAYOUTS[kind];
  if (data.length !== size) throw new AccountError('size', `${kind}: ${data.length} bytes instead of ${size}`);
  if (!Buffer.from(magic).equals(data.subarray(0, 8))) throw new AccountError('magic', `${kind}: wrong magic`);
  const out = {};
  let at = 8;
  for (const [field, type] of fields) {
    if (!type.startsWith('zero:')) out[field] = unpack(type, data, at);
    else if (data.subarray(at, at + sizeOf(type)).some(byte => byte !== 0)) throw new AccountError('reserved', `${kind}: reserved bytes at ${at} are not zero`);
    at += sizeOf(type);
  }
  return out;
}

/** Decodes an account `{owner, data}` as read from a cluster, after its owner was checked. */
export function readAccount(kind, account, program) {
  if (!account) throw new AccountError('missing', `${kind}: the account does not exist`);
  if (account.owner !== program) throw new AccountError('owner', `${kind}: owned by ${account.owner}, not by ${program}`);
  return decodeAccount(kind, account.data);
}

/** Whether `text` is a value the field of this kind of account can have: an address, or an integer in decimals. */
export function isFieldText(kind, field, text) {
  const [, type] = (Object.hasOwn(LAYOUTS, kind) ? LAYOUTS[kind].fields : []).find(([name]) => name === field) ?? [];
  if (type === 'key') return isKey(text);
  if (type === 'bytes:24') return typeof text === 'string' && /^[0-9a-f]{48}$/.test(text);
  if (!/^[ui]\d+$/.test(type) || typeof text !== 'string' || !/^(0|-?[1-9]\d*)$/.test(text)) return false;
  try { pack([type, BigInt(text)]); return true; } catch { return false; }
}
export const isAccountKind = kind => typeof kind === 'string' && Object.hasOwn(LAYOUTS, kind);

/** What tells the accounts of a kind apart from the others of their program: size and first bytes. */
export const layoutOf = kind => ({size: LAYOUTS[kind].size, magic: Buffer.from(LAYOUTS[kind].magic)});

/** Bytes the listed fields cover, for the check that a layout has no gap. */
export const layoutSizes = () => Object.fromEntries(Object.entries(LAYOUTS)
  .map(([kind, {size, fields}]) => [kind, {size, covered: fields.reduce((sum, [, type]) => sum + sizeOf(type), 8)}]));
