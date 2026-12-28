// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a curve on the chain pays and asks now, by the rules of `curve-money.mjs`. `curve` is a decoded record, `supply`
// that of its share mint, read together with it.
import {POT_CAP_BPS, U64_MAX, feesOwed, purchase, sale} from './curve-money.mjs';

const PHASES = ['open', 'frozen', 'graduated'];

/** The record as the model has it. `head` is the version of the config's release; only a curve without holders needs it. */
function moneyOf(curve, supply, head = curve.headVersion) {
  const phase = PHASES[curve.phase];
  if (!phase) throw new Error(`the curve is in phase ${curve.phase}, which exists only inside a transaction`);
  const money = {target: curve.target, curveFee: curve.feeBps, capBps: POT_CAP_BPS, epoch: BigInt(curve.epoch), resetNonce: BigInt(curve.resetNonce),
    head, bound: curve.headVersion, overtaken: curve.overtaken === 1, reopened: curve.reopened === 1, phase, supply,
    virtualShares: curve.virtualShares, reserve: curve.reserve, buffer: curve.buffer, pot: curve.pot, pool: curve.poolPart,
    protocol: curve.protocol, carry: curve.carry, ownerless: curve.ownerlessHeld};
  // Money that was sent without a purchase changes no price.
  return {...money, reserveEscrow: money.reserve, feeEscrow: feesOwed(money)};
}

/**
 * A purchase of `net`, cut to what the curve still takes: `{ok, net, fee, entry, total, minted}` and `bound`, the state it
 * is for, as `buy` takes it; or `{ok: false, refusal}`. The buyer chooses the limits from `total` and `minted`.
 */
export function quotePurchase(curve, {supply, head}, net) {
  const state = moneyOf(curve, supply, head);
  const bound = {epoch: state.epoch, resetNonce: state.resetNonce, release: supply === 0n ? head : state.bound};
  const {state: _, ...quoted} = purchase(state, {net, maxSpend: U64_MAX, minShares: 0n, ...bound});
  return quoted.ok ? {...quoted, bound} : quoted;
}

/** What a sale of `shares` pays in all, with the seller's part of the pot: `{ok, out, fee, part, total}` or the refusal. */
export function quoteSale(curve, supply, shares) {
  const {state: _, ...quoted} = sale(moneyOf(curve, supply), {shares, minTotal: 0n, acceptZero: true});
  return quoted;
}
