// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every holding of a wallet in one coin, with the command that takes it out next or what it waits for. `site` and
// `node` are those of `exits.mjs`.
import {readMarket, readPortfolio} from './core-accounts.mjs';
import {blockers} from './blockers.mjs';
import {sale} from './curve-sale.mjs';
import {REQUEST_KIND, REQUEST_STATE} from './pool-accounts.mjs';
import {resolvedRedemption, settlement} from './pool-values.mjs';
import {contractsOf} from './portfolio-assert.mjs';
import {recordsOf} from './pool-commands.mjs';
import {portfolioOf, refreshed, withdrawable} from './refreshed.mjs';
import {requestStep} from './requests.mjs';
import {readSite, tokenAccountOf, tokenAccounts} from './site.mjs';
import {readMint} from './token-accounts.mjs';

/** How long a full curve stays frozen before anyone can reopen it. */
export const REOPEN_DELAY_SECONDS = 600n;

const overdue = (market, {slot}) => slot - market.lastOracleSlot > market.maxStaleness;
const waits = (reason, needs, code) => ({reason, ...(needs && {needs}), ...(code && {code})});

/** The command that the step of a pool's next-step answer is. */
const COMMAND = {requestRedeem: 'request-redeem', settleLocked: 'settle-locked', settleFees: 'settle-fees', startWindDown: 'wind-down',
  resolve: 'resolve', clearPosition: 'clear', claimResolved: 'claim', liquidate: 'liquidate'};
const answer = (holding, amount, state, send, wait = null) => ({holding, amount, state, send, waits: wait});
const fromPool = (holding, amount, state, found, otherwise) => (found
  ? answer(holding, amount, state, COMMAND[found.send] ?? null, waits(found.reason, found.needs, found.code))
  : answer(holding, amount, state, otherwise));

function curveShares(curve, amount, supply, {now}) {
  if (curve.phase === 0) {
    return sale(curve, supply, amount) > 0n ? answer('curve shares', amount, 'curve open', 'sell')
      : answer('curve shares', amount, 'curve open', 'sell', waits('these shares are paid nothing: a sale burns them, accepted with --flags 1', null, 1179));
  }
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
function position(address, leg, market, clock, refused) {
  const state = `position, market ${market.state}`;
  const contracts = leg.side === 0 ? 0n : contractsOf(market, leg.side, leg.rawBasis);
  const out = (send, wait) => ({...answer('position', contracts, state, send, wait), portfolio: address, market: leg.market});
  if (market.state === 'resolved') return out('claim');
  if (market.state === 'windDown') return out(leg.side === 0 ? 'resolve' : refused ? 'liquidate' : 'clear');
  if (market.state !== 'active') return out(null, waits('the market account is not one of this program', null));
  if (overdue(market, clock)) return out('wind-down');
  if (leg.side === 0) return out(null, waits('the gain of a closed position is paid when the market has ended', 'the end of the market'));
  if (refused) return out('liquidate', waits('the position cannot bear its loss: only a liquidation ends it', null, refused));
  if (contracts === 0n) return out('clear', waits('the position is worth no contract: it is cleared, not sold', null));
  return out('close', waits('a close is filled against the pool at its price, spread included, bounded by your limit; if the matcher or the '
    + `market refuses it, the market ends once it has had no price for ${market.maxStaleness} slots`, 'a price limit'));
}

/** A request, or one row for each asset it still owes. */
function request(pool, address, record, clock) {
  const holding = record.kind === REQUEST_KIND.deposit ? 'deposit request' : 'redemption request';
  const out = (amount, state, send, wait) => ({...answer(holding, amount, state, send, wait), nonce: record.nonce, request: address});
  if (record.state === REQUEST_STATE.collectible) {
    return [['USDC', record.owedQuote], ['shares', record.owedShares]].filter(([, owed]) => owed > 0n)
      .map(([asset, owed]) => ({...out(owed, `owed ${asset}`, 'collect'), asset}));
  }
  if (pool.found.state !== 'active') return [out(record.amount, 'pending request', 'cancel')];
  const step = requestStep(pool.raw, record, clock);
  return [out(record.amount, 'pending request', step.send, step.code ? waits(step.reason, null, step.code) : null)];
}

function lot(pool, address, record, clock) {
  if (record.epoch < pool.record.lockEpoch) return {...answer('locked shares', record.lock, 'settled, not collected', 'collect-locked'), lot: record.number};
  const found = settlement(pool.inputs, clock).waits;
  return {...fromPool('locked shares', record.lock, 'locked', found, 'settle-locked'), lot: record.number};
}

/** The wallet's portfolios of this DEX: free money and positions, as a refresh leaves them. */
async function inCore(site, node, wallet, clock) {
  const found = [];
  for (const address of await node.list(site.core, 904, 40, wallet)) {
    const [account] = await node.load([address]);
    if (readPortfolio(account, site.core)?.dex !== site.dex) continue;
    const portfolio = await portfolioOf(site, node, address);
    const now = await refreshed(site, node, wallet, [portfolio], [address]);
    const fresh = readPortfolio(now.accounts[0], site.core);
    if (fresh.capital > 0n) {
      const out = withdrawable(fresh);
      found.push({...(out > 0n ? answer('free trading money', out, 'in Core', 'withdraw')
        : answer('free trading money', fresh.capital, 'in Core, margin of open positions', null,
          waits('the initial margin of the open positions needs it: close them first', 'closed positions', 107))), portfolio: address});
    }
    const markets = await node.load(portfolio.legs.map(leg => leg.market));
    portfolio.legs.forEach((leg, i) => found.push(position(address, leg, readMarket(markets[i], site.core), clock, now.code)));
  }
  return found;
}

/**
 * Everything `wallet` holds in this coin, and every position and free amount of its portfolios. Shares are told for
 * each of the wallet's token accounts; `account` names one that is not the associated one. A position in another coin's
 * market is told too; `close` it with that coin's site. A holding that waits for the end of the market names in
 * `blockers` what anyone can send to bring it about.
 */
export async function holdings(site, node, wallet) {
  const {curve, pool, released} = await readSite(site, node);
  if (released) throw new Error('this pool is of the released line: its holdings are told by that line\'s client');
  const clock = await node.clock();
  const found = [];
  if (curve) {
    const usual = tokenAccountOf(wallet, curve.shareMint);
    for (const {address, amount} of await tokenAccounts(node, wallet, curve.shareMint)) {
      const [mint] = pool ? [null] : await node.load([curve.shareMint]);
      const row = pool ? poolShares(pool, amount, clock) : curveShares(curve, amount, readMint(mint).supply, clock);
      found.push(address === usual ? row : {...row, account: address});
    }
  }
  found.push(...await inCore(site, node, wallet, clock));
  if (!pool) return found;
  for (const record of await recordsOf(site, node, 'request', pool.pool, wallet)) found.push(...request(pool, record.address, record, clock));
  for (const record of await recordsOf(site, node, 'lot', pool.pool, wallet)) {
    if (record.lock > 0n) found.push(lot(pool, record.address, record, clock));
  }
  const standing = await blockers(site, node, wallet, pool);
  if (!standing.length) return found;
  const waitsForTheMarket = row => row.market === pool.market || ['pool shares', 'locked shares'].includes(row.holding);
  return found.map(row => (waitsForTheMarket(row) ? {...row, blockers: standing} : row));
}
