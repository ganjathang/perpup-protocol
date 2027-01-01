// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The curve record and the Register's config of this version, and the curves of a coin. A curve is found by its terms: the
// record names them, they give the offer, and the offer with the epoch gives the address.
import {AccountError, decodeAccount} from '../../g0003/client/accounts.mjs';
import {curveAddresses} from './addresses.mjs';
import {offerKey} from './offer.mjs';
import {Incomplete} from './reads.mjs';
import {fields} from './records.mjs';

export const CURVE_SIZE = 688;
export const CURVE_MAGIC = 'PUCURVE9';
const COIN_AT = 16;
const RESERVED = [[15, 16], [536, 544]];

export const CURVE_LAYOUT = {phase: ['u8', 8], bump: ['u8', 9], reopened: ['u8', 10], overtaken: ['u8', 11], epoch: ['u16', 12], kind: ['u8', 14],
  mint: ['key', COIN_AT], shareMint: ['key', 48], escrow: ['key', 80], feeEscrow: ['key', 112], payer: ['key', 144], target: ['u64', 176],
  virtualQuote: ['u64', 184], virtualShares: ['u64', 192], reserve: ['u64', 200], feeBps: ['u64', 208], tradingFeeBps: ['u64', 216],
  openedAt: ['i64', 224], frozenAt: ['i64', 232], graduatedAt: ['i64', 240], feeAccrued: ['u64', 248], ownerlessAccrued: ['u64', 256],
  buffer: ['u64', 264], ownerlessHeld: ['u64', 272], paidFees: ['u64', 280], paidOwnerless: ['u64', 288], paidDonations: ['u64', 296],
  bufferPaid: ['u64', 304], reserveReceiver: ['key', 312], pool: ['key', 344], release: ['key', 376], evidenceCommitment: ['bytes:32', 408],
  preStateCommitment: ['bytes:32', 440], vaultBefore: ['u64', 472], supply: ['u64', 480], escrowAfter: ['u64', 488], headVersion: ['u64', 496],
  market: ['key', 504], bufferReceiver: ['key', 544], offer: ['key', 576], pot: ['u64', 608], poolPart: ['u64', 616], protocol: ['u64', 624],
  carry: ['u64', 632], capitalPaid: ['u64', 640], leverage: ['u64', 648],
  priceAccount: ['key', 656]};

/** The coin and the terms that a curve record names, as `offerKey` takes them. */
export const offerOf = ({mint, target, feeBps, tradingFeeBps, leverage, priceAccount, kind}) =>
  ({coin: mint, target, curveFee: feeBps, tradingFee: tradingFeeBps, leverage, priceAccount, kind: BigInt(kind)});

/** A curve record: exact size, mark, zero reserved bytes, and an offer that is the digest of the terms beside it. */
export function decodeCurve(data) {
  if (data.length !== CURVE_SIZE) throw new AccountError('size', `curve: ${data.length} bytes instead of ${CURVE_SIZE}`);
  if (data.subarray(0, 8).toString('latin1') !== CURVE_MAGIC) throw new AccountError('magic', 'curve: wrong magic');
  if (RESERVED.some(([from, to]) => data.subarray(from, to).some(byte => byte !== 0))) throw new AccountError('reserved', 'curve: reserved bytes are not zero');
  const curve = fields(CURVE_LAYOUT, data);
  if (offerKey(offerOf(curve)) !== curve.offer) throw new Error('curve: the offer is not that of the recorded terms');
  return curve;
}

/** The config. Four numbers of the released layout are reserved here and always zero. */
export function decodeConfig(data) {
  const {paramsVersion, curveTarget, curveFeeBps, ...config} = decodeAccount('config', data);
  if (paramsVersion || curveTarget || curveFeeBps) throw new Error('config: the reserved bytes are not zero');
  return config;
}

/** Every curve of the coin, of all its offers and epochs, each with its address. A record at another address is refused. */
export async function curvesOf(node, curveProgram, coin) {
  return (await node.list(curveProgram, CURVE_SIZE, COIN_AT, coin)).map(account => listedCurve(curveProgram, coin, account));
}

export function listedCurve(program, coin, {address, owner, data}, {named = false} = {}) {
  const curve = decodeCurve(data);
  if (named && curve.mint !== coin) throw new Error(`--market ${address} is a curve for coin ${curve.mint}; the configuration is for ${coin}`);
  if (owner !== program || curve.mint !== coin) throw new Incomplete(`the node listed a curve at ${address} for another coin or program`);
  if (curveAddresses(program, curve.offer, curve.epoch).curve !== address) {
    throw new Incomplete(`the node listed a curve at ${address}, which is not the address of its terms`);
  }
  return {address, ...curve};
}
