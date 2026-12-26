// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every holding of a wallet in one coin, with the command that takes it out next or what it waits for. `site` and
// `node` are those of `exits.mjs`.
import {readMarket, readPortfolio} from './core-accounts.mjs';
import {balance, readSite, tokenAccountOf, withdrawable} from './exits.mjs';
import {REQUEST_KIND, REQUEST_STATE, readRecord} from './pool-accounts.mjs';
import {resolvedRedemption, settlement} from './pool-values.mjs';
import {policyConstants} from '../sources/policy/commitment.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
/** How long a full curve stays frozen before anyone can reopen it. */
export const REOPEN_DELAY_SECONDS = 600n;

const overdue = (market, {slot}) => slot - market.lastOracleSlot > market.maxStaleness;
const waits = (reason, needs, code) => ({reason, ...(needs && {needs}), ...(code && {code})});

/** The command that the step of a pool's next-step answer is. */
const COMMAND = {requestRedeem: 'request-redeem', settleLocked: 'settle-locked', settleFees: 'settle-fees', startWindDown: 'wind-down',
  resolve: 'resolve', clearPosition: 'clear', claimResolved: 'claim'};
const answer = (holding, amount, state, send, wait = null) => ({holding, amount, state, send, waits: wait});
const fromPool = (holding, amount, state, found, otherwise) => (found
  ? answer(holding, amount, state, COMMAND[found.send] ?? null, waits(found.reason, found.needs, found.code))
  : answer(holding, amount, state, otherwise));

function curveShares(curve, amount, {now}) {
  if (curve.phase === 0) return answer('curve shares', amount, 'curve open', 'sell');
  const due = curve.frozenAt + REOPEN_DELAY_SECONDS;
  return now >= due ? answer('curve shares', amount, 'curve full, market not started', 'reopen')
    : answer('curve shares', amount, 'curve full, market not started', null,
      waits(`a full curve can be reopened at time ${due}; anyone can start its market before that`, 'time', 1181));
}

function poolShares(pool, amount, clock) {
  const found = resolvedRedemption(pool.inputs, clock, amount, {held: amount, flags: 1}).waits;
  return fromPool('pool shares', amount, `pool shares, market ${pool.found.state}`, found, 'redeem');
}

/** A position of the wallet's portfolio in the market of `leg`, as that market stands. */
function position(address, leg, market, clock) {
  const state = `position, market ${market.state}`;
  const out = (send, wait) => ({...answer('position', leg.rawBasis, state, send, wait), portfolio: address, market: leg.market});
  if (market.state === 'resolved') return out('claim');
  if (market.state === 'windDown') return out(leg.side === 0 ? 'resolve' : 'clear');
  if (market.state !== 'active') return out(null, waits('the market account is not one of this program', null));
  if (overdue(market, clock)) return out('wind-down');
  if (leg.side === 0) return out(null, waits('the gain of a closed position is paid when the market has ended', 'the end of the market'));
  return out('close', waits('a close is filled at the last price; if the matcher or the market refuses it, the market ends once it has had no price for '
    + `${market.maxStaleness} slots`, 'a price limit'));
}

function request(pool, address, record, clock) {
  const holding = record.kind === REQUEST_KIND.deposit ? 'deposit request' : 'redemption request';
  const out = (amount, state, send, wait) => ({...answer(holding, amount, state, send, wait), nonce: record.nonce, request: address});
  if (record.state === REQUEST_STATE.collectible) {
    return out(record.kind === REQUEST_KIND.deposit ? record.owedQuote : record.owedShares,
      record.kind === REQUEST_KIND.deposit ? 'returned deposit' : 'owed payout', 'collect');
  }
  if (pool.found.state !== 'active') return out(record.amount, 'pending request', 'cancel');
  const from = record.requestSlot + POLICY.LP_CANCEL_MIN_SLOTS;
  if (clock.slot < from) {
    return out(record.amount, 'pending request', 'execute', waits(`execution needs a price published after the request; without one the owner cancels from slot ${from}`,
      'anyone with a current price update, or time', 1434));
  }
  return out(record.amount, 'pending request', 'cancel', waits('if a price was published after the request, this is refused (1435): execute it with a current price, '
    + `or cancel after ${POLICY.LP_OUTAGE_SLOTS} slots without any publication`, null));
}

function lot(pool, address, record, clock) {
  if (record.epoch < pool.record.lockEpoch) return {...answer('locked shares', record.lock, 'settled, not collected', 'collect-locked'), lot: record.number};
  const found = settlement(pool.inputs, clock).waits;
  return {...fromPool('locked shares', record.lock, 'locked', found, 'settle-locked'), lot: record.number};
}

/**
 * Everything `wallet` holds in this coin, and every position and free amount of its portfolios. `shareAccount` is the
 * wallet's share account, its associated one unless named. A position in another coin's market is told too; `close` it with
 * that coin's site.
 */
export async function holdings(site, node, wallet, {shareAccount} = {}) {
  const {curve, pool, released} = await readSite(site, node);
  if (released) throw new Error('this pool is of the released line: its holdings are told by that line\'s client');
  const clock = await node.clock();
  const found = [];
  if (curve) {
    const [account] = await node.load([shareAccount ?? tokenAccountOf(wallet, curve.shareMint)]);
    const amount = balance(account);
    if (amount > 0n) found.push(pool ? poolShares(pool, amount, clock) : curveShares(curve, amount, clock));
  }
  for (const address of await node.list(site.core, 904, 40, wallet)) {
    const portfolio = readPortfolio((await node.load([address]))[0], site.core);
    if (!portfolio || portfolio.dex !== site.dex) continue;
    if (portfolio.capital > 0n) {
      const out = withdrawable(portfolio);
      found.push({...(out > 0n ? answer('free trading money', out, 'in Core', 'withdraw')
        : answer('free trading money', portfolio.capital, 'in Core, margin of open positions', null,
          waits('the initial margin of the open positions needs it: close them first', 'closed positions', 107))), portfolio: address});
    }
    const markets = await node.load(portfolio.legs.map(leg => leg.market));
    portfolio.legs.forEach((leg, i) => found.push(position(address, leg, readMarket(markets[i], site.core), clock)));
  }
  if (!pool) return found;
  // Both lists are over every pool of the Wrapper; this coin's are those that name its pool.
  for (const [size, offset, kind, told] of [[208, 48, 'request', request], [104, 56, 'lot', lot]]) {
    for (const address of await node.list(site.wrapper, size, offset, wallet)) {
      const record = readRecord(kind, (await node.load([address]))[0], site.wrapper);
      if (record?.pool !== pool.pool || (kind === 'lot' && record.lock === 0n)) continue;
      found.push(told(pool, address, record, clock));
    }
  }
  return found;
}

