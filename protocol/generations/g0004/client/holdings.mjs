// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every holding of a wallet in one coin, with the command that takes it out next or what it waits for. `site` and
// `node` are those of `exits.mjs`.
import {RELEASED, lineOf} from './lines.mjs';
import {blockers} from './blockers.mjs';
import {sale} from './curve-sale.mjs';
import {isCurrent, listedMarkets, otherReleaseRow, sidesOf} from './markets.mjs';
import {resolvedRedemption} from './pool-values.mjs';
import {contractsOf} from './portfolio-assert.mjs';
import {rentTerms} from './rent.mjs';
import {executionPlan, recordsOf} from './pool-commands.mjs';
import {depositPreview, poolView, redemptionPreview} from './pool-snapshot.mjs';
import {CORE_INSOLVENT, liquidates, portfolioAfter, portfolioFrom, portfolioOf, refreshed, unrefreshed, withdrawable} from './refreshed.mjs';
import {again, present, readable} from './reads.mjs';
import {OWN_EXECUTION, answer, executionReturnReason, requestRows, waits} from './requests.mjs';
import * as lp from './instructions/lp.mjs';
import {REQUEST_KIND} from './pool-accounts.mjs';
import {releasedHoldings} from './released.mjs';
import {releasedRows} from './released-portfolio.mjs';
import {checkDex, heldBack, readCurveMoney, readSite, tokenAccountOf, tokenAccounts, walletTokens} from './site.mjs';
import {readMint} from './token-accounts.mjs';

/** How long a full curve stays frozen before anyone can reopen it. */
export const REOPEN_DELAY_SECONDS = 600n;

const overdue = (market, {slot}) => slot - market.lastOracleSlot > market.maxStaleness;

/** The command that the step of a pool's next-step answer is. */
const COMMAND = {requestRedeem: 'request-redeem', settleFees: 'settle-fees', startWindDown: 'wind-down',
  resolve: 'resolve', clearPosition: 'clear', claimResolved: 'claim', liquidate: 'liquidate'};
const fromPool = (holding, amount, state, found, otherwise) => (found
  ? answer(holding, amount, state, COMMAND[found.send] ?? null, waits(found.reason, found.needs, found.code))
  : answer(holding, amount, state, otherwise));

function curveShares(curve, amount, supply, {now}) {
  if (curve.phase === 0) {
    const state = curve.overtaken === 1 ? 'curve overtaken' : 'curve open';
    return sale(curve, supply, amount) > 0n ? answer('curve shares', amount, state, 'sell')
      : answer('curve shares', amount, state, 'sell', waits('these shares are paid nothing: a sale burns them, accepted with --flags 1', null, 1179));
  }
  const due = curve.frozenAt + REOPEN_DELAY_SECONDS;
  return now >= due ? answer('curve shares', amount, 'curve full, market not started', 'reopen')
    : answer('curve shares', amount, 'curve full, market not started', null,
      waits(`a full curve can be reopened at time ${due}; anyone can start its market before that`, 'time', 1181));
}

function poolShares(pool, amount, clock, liquidity) {
  const state = `pool shares, market ${pool.found.state}`;
  if (!pool.inputs.portfolio) {
    return {...answer('pool shares', amount, state, null, waits('the pool portfolio cannot be read')),
      pool: pool.pool, market: pool.market, ...(liquidity && {liquidity})};
  }
  const found = resolvedRedemption(pool.inputs, clock, amount, {held: amount, flags: 1}).waits;
  return {...fromPool('pool shares', amount, state, found, 'redeem'),
    pool: pool.pool, market: pool.market, ...(liquidity && {liquidity})};
}

/** A position of the wallet's portfolio in the market of `leg`, as that market stands. */
function position(address, leg, market, clock, refused, liquidatable) {
  const state = `position, market ${market.state}`;
  const contracts = leg.side === 0 ? 0n : contractsOf(market, leg.side, leg.rawBasis);
  const out = (send, wait) => ({...answer('position', contracts, state, send, wait), portfolio: address, market: leg.market,
    markPrice: market.markPrice, side: leg.side === 1 ? 'long' : leg.side === 2 ? 'short' : null});
  if (market.state === 'resolved') return out('claim');
  const insolvent = refused === CORE_INSOLVENT && liquidatable;
  const unknown = () => out(null, waits(unrefreshed(refused), null, refused));
  if (market.state === 'windDown') {
    if (leg.side === 0) return out('resolve');
    return insolvent ? out('liquidate') : refused === null ? out('clear') : unknown();
  }
  if (market.state !== 'active') return out(null, waits('the market account is not one of this program', null));
  if (overdue(market, clock)) return out('wind-down');
  if (leg.side === 0) return out(null, waits('this position is closed and nothing is owed for it', null));
  if (insolvent) return out('liquidate', waits('the position cannot bear its loss: only a liquidation ends it', null, refused));
  if (refused !== null) return unknown();
  if (contracts === 0n) return out('clear', waits('the position is worth no contract: it is cleared, not sold', null));
  return out('close', waits('a close is filled against the pool at its price, spread included, bounded by your limit; if the matcher or the '
    + `market refuses it, the market ends once it has had no price for ${market.maxStaleness} slots`, 'a price limit'));
}

/** A step on a portfolio names it, and a liquidation of the pool's is simulated before it is named. */
async function addressed(site, node, wallet, pool, standing, row) {
  if (row.portfolio || !['liquidate', 'clear', 'claim'].includes(row.send)) return row;
  if (row.send === 'liquidate') {
    const passes = await liquidates(site, node, wallet, await portfolioOf(site, node, pool.portfolio));
    return passes ? {...row, portfolio: pool.portfolio} : {...row, send: null};
  }
  const first = standing.find(blocker => blocker.command === row.send);
  return first ? {...row, portfolio: first.portfolio} : {...row, send: null};
}

/** What the portfolio at `address` would be behind a refresh, or null when it is refused. */
async function behind(site, node, wallet, address) {
  const now = await refreshed(site, node, wallet, [await portfolioOf(site, node, address)], [address]);
  return now.code === null ? portfolioAfter(site, now.accounts[0]) : null;
}

/**
 * The gain of a closed position. Core pays it at a refresh once enough losers have settled their losses in the market, so
 * the next portfolio whose refresh takes a loss is named, also where one refresh is not enough.
 */
async function unpaidGain(site, node, wallet, address, leg) {
  const {list: [size], dexAt, readPortfolio} = lineOf(site);
  const row = {...answer('unpaid gain', leg.posPnl, 'position closed, the gain waits', null), portfolio: address, market: leg.market};
  const losers = [];
  for (const account of await node.list(site.core, size, dexAt, site.dex)) {
    const other = account.address;
    const found = readable(readPortfolio(account, site.core), 'a portfolio');
    if (other === address || !found?.legs.some(held => held.market === leg.market && held.side !== 0)) continue;
    const then = await behind(site, node, wallet, other);
    if (then && then.capital < found.capital) losers.push(other);
  }
  if (!losers.length) {
    return {...row, waits: waits('no refresh of a portfolio in this market pays it now: a loser has to settle, or the market to end')};
  }
  const more = losers.length > 1 ? `; ${losers.length - 1} more after this refresh` : '';
  return {...row, state: `${row.state}${more}`, send: 'refresh', portfolio: losers[0], yours: address};
}

/** The wallet's portfolios of this DEX: free money and positions, as a refresh leaves them. */
async function inCore(site, node, wallet, clock) {
  const {list: [size, ownerAt], readPortfolio, readMarket} = lineOf(site);
  const found = [];
  for (const account of await node.list(site.core, size, ownerAt, wallet)) {
    const {address} = account;
    if (readable(readPortfolio(account, site.core), 'a portfolio').dex !== site.dex) continue;
    const portfolio = await portfolioFrom(site, node, address, account);
    // A position is worth what its market says in the same state. A resolved market does not change any more.
    const moving = portfolio.legs.filter(leg => leg.side !== 0 && leg.state !== 'resolved').map(leg => leg.market);
    const now = await refreshed(site, node, wallet, [portfolio], [address, ...moving]);
    const liquidatable = now.code === CORE_INSOLVENT && await liquidates(site, node, wallet, portfolio);
    // Without a refresh the stored capital is not what a command would find, so no figure is told.
    const fresh = now.code === null ? portfolioAfter(site, now.accounts[0]) : null;
    if (!fresh && portfolio.capital > 0n) {
      found.push({...answer('free trading money', null, 'in Core', null, waits(unrefreshed(now.code), null, now.code)), portfolio: address});
    } else if (fresh?.capital > 0n) {
      const out = withdrawable(fresh);
      found.push({...(out > 0n ? answer('free trading money', out, 'in Core', 'withdraw')
        : answer('free trading money', fresh.capital, 'in Core, margin of open positions', null,
          waits('the initial margin of the open positions needs it: close them first', 'closed positions', 107))), portfolio: address});
    }
    // The legs as the refresh leaves them: a gain that it pays takes its leg with it.
    const {legs} = fresh ?? readable(readPortfolio(now.accounts[0], site.core), 'a portfolio');
    const known = new Map(moving.map((key, i) => [key, now.accounts[i + 1]]));
    const others = legs.map(leg => leg.market).filter(key => !known.has(key));
    for (const [i, account] of (others.length ? await node.load(others) : []).entries()) known.set(others[i], account);
    for (const leg of legs) {
      const market = readMarket(present(known.get(leg.market), `the market ${leg.market}`), site.core);
      found.push(leg.side === 0 && leg.posPnl > 0n && market.state === 'active' && !overdue(market, clock)
        ? await unpaidGain(site, node, wallet, address, leg)
        : position(address, leg, market, clock, now.code, liquidatable));
    }
  }
  return found;
}

/**
 * Everything `wallet` holds in this coin, and every position and free amount of its portfolios. Shares are told for
 * each of the wallet's token accounts; `account` names one that is not the associated one. A position in another coin's
 * market is told too; `close` it with that coin's site. A holding that waits for the end of the market names in
 * `blockers` what anyone can send to bring it about.
 */
export const holdings = (site, node, wallet) => again(node, () =>
  isCurrent(site) && !site.terms ? coinHoldings(site, node, wallet) : readHoldings(site, node, wallet));

const releaseHolding = ({coin, curve, pool, market, release, wrapper}) =>
  ({...answer('market', null, 'other release', null), coin, curve, pool, market, release, wrapper});

async function coinHoldings(site, node, wallet) {
  const markets = await listedMarkets(site, node);
  await checkDex(site, node);
  const clock = await node.clock();
  const portfolios = await inCore(site, node, wallet, clock);
  const inCoin = new Set(markets.map(row => row.market).filter(Boolean));
  const rows = portfolios.filter(row => !inCoin.has(row.market));
  const tokens = markets.some(row => row.marketState !== 'other release') ? await walletTokens(node, wallet) : [];
  for (const row of markets) {
    const {terms, epoch, curve, market, marketState} = row;
    if (marketState === 'other release') {
      rows.push(releaseHolding(row));
      continue;
    }
    const legs = portfolios.filter(row => row.market === market);
    const held = await readHoldings({...site, terms, epoch}, node, wallet, {clock, portfolios: legs, tokens});
    rows.push(...held.map(row => ({...row, curve})));
  }
  return rows;
}

async function readHoldings(site, node, wallet, shared = {}) {
  const {curve, pool, released, otherRelease, older: releasedCore} = await readSite(site, node, undefined, {allowOtherRelease: true});
  if (otherRelease) {
    await checkDex(site, node);
    const clock = shared.clock ?? await node.clock();
    return [releaseHolding({coin: site.mint, curve: curve.key, ...otherReleaseRow(curve, otherRelease)}),
      ...await inCore(site, node, wallet, clock)];
  }
  // Portfolios belong to the DEX, not to the coin: their layout is the DEX's, also while the coin has no market.
  if (releasedCore) site = {...site, line: RELEASED};
  const clock = shared.clock ?? await node.clock();
  if (released) {
    const older = {...site, line: RELEASED};
    return [...await releasedHoldings(older, node, wallet, released, clock, await rentTerms(node)),
      ...await releasedRows(older, node, wallet, released, await inCore(older, node, wallet, clock))];
  }
  const found = [];
  const view = pool && poolView(site, node, wallet, pool);
  if (curve) {
    const usual = tokenAccountOf(wallet, curve.shareMint);
    const shares = await tokenAccounts(node, wallet, curve.shareMint, shared.tokens);
    let liquidity;
    if (shares.length && pool?.found.state === 'active') {
      const {values, reason, pricedAt} = await view.snapshot();
      liquidity = values ? {freeUsdcBaseUnits: values.available, reservedUsdcBaseUnits: values.reserve, poolEquityUsdcBaseUnits: values.equity,
        positionValueUsdcBaseUnits: values.value, markPrice: pricedAt.markPrice} : {unavailable: reason};
    }
    const now = shares.length && !pool ? await readCurveMoney(site, node) : null;
    for (const {address, amount, account} of shares) {
      let row = pool ? poolShares(pool, amount, clock, liquidity) : curveShares(now.curve, amount, readMint(present(now.mint, 'the share mint')).supply, clock);
      if (pool && ['request-redeem', 'redeem'].includes(row.send)) {
        const held = heldBack(account);
        if (held) row = {...row, send: null, waits: waits(held)};
      }
      found.push(address === usual ? row : {...row, account: address});
    }
  }
  const portfolios = shared.portfolios ?? await inCore(site, node, wallet, clock);
  found.push(...(releasedCore ? await releasedRows(site, node, wallet, null, portfolios) : portfolios));
  if (!pool) return found;
  for (const record of await recordsOf(site, node, 'request', pool.pool, wallet)) {
    const trial = async () => executionPlan(site, node, wallet, pool, await view.prices(),
      [lp.executeRequest(pool, {payer: wallet, request: record.address, record})]);
    const rows = await requestRows(pool.raw, pool.found.state, record.address, record, clock, trial);
    const preview = !executionReturnReason(pool.found.state, record, clock.slot) && rows.some(row => row.send === 'execute')
      && (record.kind === REQUEST_KIND.deposit ? depositPreview(await view.snapshot(), record)
        : redemptionPreview(await view.snapshot(), {...record, shares: record.amount}));
    found.push(...rows.map(row => ({...row, pool: pool.pool, market: pool.market,
      ...(preview?.returnReason && row.send === 'execute' && {waits: waits(`${preview.returnReason}. Your execute: ${OWN_EXECUTION}`)})})));
  }
  const standing = await blockers(site, node, wallet, pool);
  const waitsForTheMarket = row => row.market === pool.market || row.holding === 'pool shares';
  const rows = [];
  for (const row of found) {
    const complete = await addressed(site, node, wallet, pool, standing, row);
    const told = !releasedCore && complete.market === pool.market ? {...complete, ...sidesOf(pool.inputs.market)} : complete;
    rows.push(standing.length && waitsForTheMarket(row) ? {...told, blockers: standing} : told);
  }
  return rows;
}
