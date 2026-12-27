// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What a pending request waits for, by the Wrapper's rules on cancellation and execution (`Wrapper/LpRules.lean`).
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
/** How far a reference price may be shown in a pool unit that is larger than its own, by the difference. */
const SHOWN_LIMIT = [12n, 11n, 10n, 9n, 8n, 7n, 6n, 5n, 4n].map(power => 10n ** power);

const since = (slot, then) => (slot < then ? 0n : slot - then);
const quiet = (slot, last) => slot >= last && slot - last >= POLICY.LP_OUTAGE_SLOTS;
const qualifies = (postedSlot, publishTime, record) => postedSlot > record.requestSlot && publishTime > record.requestTime;

/** The code of a refused cancellation in an active market, or 0. */
export function cancelCode({priced, interrupted, owner, armed, age}) {
  if (priced) {
    if (age >= POLICY.LP_EXPIRY_SLOTS || (interrupted && age >= POLICY.LP_OUTAGE_SLOTS)) return owner ? 0 : 1437;
    return 1435;
  }
  if (age < POLICY.LP_CANCEL_MIN_SLOTS) return 1434;
  if (age < POLICY.LP_RETURN_SLOTS) return !owner ? 1437 : armed ? 1438 : 0;
  return 0;
}

/** `price` and `mintRef` are the pool's two accounts; `{send, code, reason}` for the owner of the request. */
export function requestStep({price, mintRef}, record, {slot, now}) {
  const shown = decodeAccount('price', price.data);
  const reference = decodeAccount('mintRef', mintRef.data);
  const unit = Number(shown.unit) - Number(reference.refUnit);
  const current = qualifies(shown.postedSlot, shown.publishTime, record);
  const newer = reference.hasHistory === 1 && qualifies(reference.refPostedSlot, reference.refTime, record)
    && unit >= 0 && unit <= 8 && reference.refPrice <= SHOWN_LIMIT[unit];
  const interrupted = reference.hasHistory === 1 && quiet(slot, reference.refPostedSlot) && (reference.armed === 0 || quiet(slot, reference.candPostedSlot));
  const armed = reference.armed === 1 && reference.armedAt <= now && now - reference.armedAt < POLICY.ARMED_SECONDS;
  const code = cancelCode({priced: current || newer, interrupted, owner: true, armed, age: since(slot, record.requestSlot)});
  if (code === 0) return {send: 'cancel'};
  if (current) return {send: 'execute'};
  if (newer) return {send: 'execute', code: 1432, reason: 'a round after the request exists: anyone publishes it to the price account, then execute'};
  if (code === 1438) {
    return {send: 'execute', code, reason: 'a movement limit is armed: execute with the next accepted price, or cancel once it lapses or '
      + `from slot ${record.requestSlot + POLICY.LP_RETURN_SLOTS}`};
  }
  return {send: 'execute', code, reason: 'execution needs a price published after the request; without one the owner cancels from slot '
    + `${record.requestSlot + POLICY.LP_CANCEL_MIN_SLOTS}`};
}
