// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Which request a command acts on, and what a pending request waits for, by the Wrapper's rules on cancellation and execution (`Wrapper/LpRules.lean`).
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';
import {REQUEST_KIND, REQUEST_STATE, readPrice, readReference} from './pool-accounts.mjs';
import {RELEASED_ARMED_SECONDS, isEvidenceUsable} from './pool-values.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
/** How far a reference price may be shown in a pool unit that is larger than its own, by the difference. */
const SHOWN_LIMIT = [12n, 11n, 10n, 9n, 8n, 7n, 6n, 5n, 4n].map(power => 10n ** power);

const since = (slot, then) => (slot < then ? 0n : slot - then);
const quiet = (slot, last) => slot >= last && slot - last >= POLICY.LP_OUTAGE_SLOTS;
const qualifies = (postedSlot, publishTime, record) => postedSlot > record.requestSlot && publishTime > record.requestTime;
const returnSlot = record => record.requestSlot + POLICY.LP_PRICE_WINDOW_SLOTS;

/** What the holder's execution of a request does that cannot be filled as signed at the signing. */
export const OWN_EXECUTION = 'Filled if it can be within the signed limits then, otherwise what you put in comes back.';

/** What a pending request is while it cannot be filled as signed. */
export const WAITING = 'While it cannot be filled within the signed limits, the request waits, at most 1,500 slots. Anyone can fill it once it can, '
  + 'as long as the price that the pool of the coin shows then is near the mark; its owner can at any price within those limits. Its owner can get back what went in by executing it; anyone can return that once those slots are over or the market stops running.';

/** The mark is not at the newest price: the price steps bring it there. */
export const MARK_BEHIND = 1418;
/** There is no look of this slot, or it has no price: no price step but the look itself brings one. */
export const NO_LOOK = 1474;

/** Why execution returns the escrowed asset without pricing it. */
export function executionReturnReason(marketState, record, slot) {
  if (marketState === 'gone' || marketState === 'resolved' || marketState === 'windDown') {
    return 'market ended';
  }
  return marketState === 'active' && slot >= returnSlot(record) ? 'expired' : null;
}

/** The code of a refused cancellation in an active market, or 0. */
export function cancelCode({priced, interrupted, owner, armed, age, window = POLICY.LP_PRICE_WINDOW_SLOTS}) {
  if (priced) {
    if (age >= window || (interrupted && age >= POLICY.LP_OUTAGE_SLOTS)) return owner ? 0 : 1437;
    return 1435;
  }
  if (age < POLICY.LP_CANCEL_MIN_SLOTS) return 1434;
  if (age < POLICY.LP_RETURN_SLOTS) return !owner ? 1437 : armed ? 1438 : 0;
  return 0;
}

/** The same for this line, whose pool reads its price account alone. */
function pricedStep({price}, record, {slot}, window) {
  const shown = readPrice(price);
  const current = qualifies(shown.postedSlot, shown.publishTime, record);
  const code = cancelCode({priced: current, interrupted: quiet(slot, shown.postedSlot), owner: true, armed: false,
    age: since(slot, record.requestSlot), window});
  if (code === 0) return {send: 'cancel'};
  if (current) return {send: 'execute'};
  return {send: 'execute', code, reason: 'execution needs a price published after the request; without one the owner cancels from slot '
    + `${record.requestSlot + POLICY.LP_CANCEL_MIN_SLOTS}`};
}

/** `{send, code, reason}` for the owner of the request. `price` is the pool's price account; the released line also
    gives its `mintRef`. */
export function requestStep(accounts, record, clock, window) {
  const {price, mintRef} = accounts, {slot, now} = clock;
  if (!mintRef) return pricedStep(accounts, record, clock, window);
  const shown = decodeAccount('price', price.data);
  const reference = decodeAccount('mintRef', mintRef.data);
  const unit = Number(shown.unit) - Number(reference.refUnit);
  const current = qualifies(shown.postedSlot, shown.publishTime, record);
  const newer = reference.hasHistory === 1 && qualifies(reference.refPostedSlot, reference.refTime, record)
    && unit >= 0 && unit <= 8 && reference.refPrice <= SHOWN_LIMIT[unit];
  const interrupted = reference.hasHistory === 1 && quiet(slot, reference.refPostedSlot) && (reference.armed === 0 || quiet(slot, reference.candPostedSlot));
  const armed = reference.armed === 1 && reference.armedAt <= now && now - reference.armedAt < RELEASED_ARMED_SECONDS;
  const code = cancelCode({priced: current || newer, interrupted, owner: true, armed, age: since(slot, record.requestSlot), window});
  if (code === 0) return {send: 'cancel'};
  if (current) return {send: 'execute'};
  if (newer) return {send: 'execute', code: 1432, reason: 'a round after the request exists: anyone publishes it to the price account, then execute'};
  if (code === 1438) {
    if (window === undefined) {
      return {send: 'execute', code, reason: 'a movement limit is armed: execute with the next accepted price, cancel once it lapses, '
        + `or execute from slot ${returnSlot(record)} to return the request`};
    }
    return {send: 'execute', code, reason: 'a movement limit is armed: execute with the next accepted price, or cancel once it lapses or '
      + `from slot ${record.requestSlot + POLICY.LP_RETURN_SLOTS}`};
  }
  return {send: 'execute', code, reason: 'execution needs a price published after the request; without one the owner cancels from slot '
    + `${record.requestSlot + POLICY.LP_CANCEL_MIN_SLOTS}`};
}

/** The request with that number, or the only one in that state; never a guess among several. */
export function chooseRequest(records, state, nonce) {
  const open = records.filter(record => record.state === state);
  const found = nonce === undefined ? (open.length === 1 ? open[0] : undefined) : open.find(record => record.nonce === nonce);
  if (found) return found;
  const numbers = open.map(record => record.nonce).sort((a, b) => a - b).join(', ');
  if (!open.length) throw new Error('there is no such request');
  throw new Error(nonce === undefined ? `${open.length} requests are open: name one with --nonce (${numbers})`
    : `there is no such request: --nonce is one of ${numbers}`);
}

/** Everything that a request says and is owed: one that differs in any of it is another request of the same number. */
const SAID = ['nonce', 'pool', 'user', 'kind', 'amount', 'minOut', 'maxForfeit', 'flags', 'requestSlot', 'requestTime', 'quoteAccount', 'shareAccount',
  'state', 'owedQuote', 'owedShares'];
const bindingOf = record => Object.fromEntries(SAID.map(name => [name, record[name]]));
/** Stops unless `record` is the request that the command chose: `chosen` is its record or its binding. */
export function sameRequest(chosen, record) {
  if (record && SAID.every(name => record[name] === chosen[name])) return record;
  throw new Error(`request ${chosen.nonce}, which this command began with, is gone or no longer in that state: somebody has executed, cancelled or `
    + 'collected it. The command ends here and acts on no other request; `status` shows what is open');
}

/**
 * The request that a command acts on: the one of that number, or the only one in that state. `choice` keeps it for as long
 * as the command runs: `bound` tells it, `record` is what was read of it. A command that is bound to a request acts on that
 * one or stops, whatever else is open by then. `all()` lists the wallet's requests and `numbered(nonce)` reads one.
 */
export async function requestFor(choice = {}, state, nonce, {all, numbered}) {
  const {bound} = choice;
  const number = bound?.nonce ?? nonce;
  const records = number === undefined ? await all() : await numbered(number);
  if (bound) sameRequest(bound, records[0]);
  const record = chooseRequest(records, state, number);
  choice.bound = bindingOf(record);
  choice.record = record;
  return record;
}

/** Execution and cancellation pay the accounts of the request; an option naming another is not silently dropped. */
export function refuseOther(command, named, record, chosen) {
  for (const [name, option, recorded] of [['userQuote', '--quote-account', record.quoteAccount], ['userShares', '--share-account', record.shareAccount]]) {
    if (name !== chosen && named[name] !== undefined && named[name] !== recorded) {
      throw new Error(`${command} uses the account that the request recorded (${recorded}): ${option} ${named[name]} would not be used`);
    }
  }
}

/**
 * When pricing or cancelling a request, recommend `execute` only if the published price can be used now and the trial passes.
 * `trial()` gives `{code, reason, pricesFirst}`: the refusal or null, why, and whether the price has to go first.
 */
export async function nextStep(raw, record, clock, trial, window) {
  const step = requestStep(raw, record, clock, window);
  if (step.send !== 'execute') return step;
  if (step.code) return {...step, send: null};
  if (!isEvidenceUsable({price: readPrice(raw.price), mintRef: raw.mintRef && readReference(raw.mintRef)}, clock)) {
    return {send: null, reason: 'the published price is too old or a movement limit is armed: execute once anyone has published a current one (`price`)'};
  }
  const {code, reason, pricesFirst} = await trial();
  if (pricesFirst) return {...step, reason: 'the market has not taken the newest price of its source yet: `execute` brings it there first'};
  return code === null ? step : {send: null, reason: code === NO_LOOK ? reason : `the execution is refused now (${code})`};
}

/** One row of `holdings`. */
export const answer = (holding, amount, state, send, wait = null) => ({holding, amount, state, send, waits: wait});
export const waits = (reason, needs, code) => ({reason, ...(needs && {needs}), ...(code && {code})});

/** A request, or one row for each asset it still owes. `trial` simulates priced execution. `window` is supplied for the released line. */
export async function requestRows(raw, marketState, address, record, clock, trial, window) {
  const holding = record.kind === REQUEST_KIND.deposit ? 'deposit request' : 'redemption request';
  const out = (amount, state, send, wait) => ({...answer(holding, amount, state, send, wait), nonce: record.nonce, request: address});
  if (record.state === REQUEST_STATE.collectible) {
    return [['USDC', record.owedQuote], ['shares', record.owedShares]].filter(([, owed]) => owed > 0n)
      .map(([asset, owed]) => ({...out(owed, `owed ${asset}`, 'collect'), asset}));
  }
  if (window === undefined && clock.slot >= returnSlot(record)) {
    return [out(record.amount, 'pricing window expired, anyone can return this request', 'execute')];
  }
  if (marketState !== 'active') return [out(record.amount, 'pending request', 'cancel')];
  const step = await nextStep(raw, record, clock, trial, window);
  return [out(record.amount, 'pending request', step.send, step.reason ? waits(step.reason, null, step.code) : null)];
}
