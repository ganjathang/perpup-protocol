// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Commands on a portfolio. `clear`, `claim`, `liquidate`, `wind-down` and `resolve` need no owner: anyone may send
// them, and whoever waits for the end of a market does.
import {withRefreshes} from './attempt.mjs';
import * as core from './instructions/core.mjs';
import * as lp from './instructions/lp.mjs';
import {lineOf} from './lines.mjs';
import {TOO_LARGE, fits} from './packet.mjs';
import {SIDE} from './core-accounts.mjs';
import {encodeBase58} from '../../../../client/lib/solana.mjs';
import {createTable, tableAddresses, tableAt, tableSize} from './close-table.mjs';
import {recordPrice} from './instructions/adapter.mjs';
import {PRICE_RECORD, instructionsOf, looksOf, newestLooks, priceSource} from './price-steps.mjs';
import {AROUND_TRADE} from './portfolio-assert.mjs';
import {CORE_INSOLVENT, liquidation, need, ownPortfolio, portfolioAfter, portfolioOf, pricesFor, refresh, refusal, refreshed, unrefreshed, withdrawable, withPrices} from './refreshed.mjs';
import {tokenAccountOf} from './site.mjs';

function marketOf(found) {
  const pool = need(found.pool, 'the selected curve has no market');
  if (['gone', 'malformed'].includes(pool.found?.state)) throw new Error('the selected pool has no readable Core market');
  return pool.market;
}

/** Core's highest price: a buy limited by it is not limited. */
const ANY_PRICE = 1_000_000_000_000n;

/** A refusal that a newer price can lift. */
const forNow = (message, more) => refusal(message, {forNow: true, ...more});

/**
 * The close that the pool takes in full, bound by an assertion before the fills and one behind them. `refreshes(markets)`
 * and `body(markets)` of what it returns are its parts behind the price steps once the positions in those markets are gone.
 */
async function closeNow(site, node, wallet, {portfolio, limit, amount}, found) {
  const line = lineOf(site);
  const market = marketOf(found);
  const {pool} = found;
  const taker = await portfolioOf(site, node, portfolio, wallet);
  const leg = taker.legs.find(l => l.market === market && l.side !== 0);
  if (!leg) throw Object.assign(new Error('there is no position in this market'), {noPosition: true, market});
  const maker = await portfolioOf(site, node, pool.portfolio);
  const addresses = [portfolio, pool.portfolio, market];
  const buys = leg.side === 2;
  // The matcher checks the mark that the steps bring, and the look beside it.
  const check = line.markCheck(site, pool);
  // A close on a market priced from a pool carries the new look of that price, so its look is built in every reading.
  const also = check.length ? pool.price : undefined;
  const read = async after => {
    const now = await refreshed(site, node, wallet, [maker, taker], addresses, {own: market, also, after});
    if (now.code !== null) {
      throw (now.code === CORE_INSOLVENT ? refusal : forNow)(now.old ?? unrefreshed(now.code));
    }
    const [mine, theirs] = [0, 1].map(i => portfolioAfter(site, now.accounts[i]));
    const state = line.readMarket(now.accounts[2], site.core);
    return {mine, state, theirHolding: line.holding(theirs, state, market, site.dex), steps: now.steps, looks: now.looks, old: now.old};
  };
  let seen = await read([]);
  const held = line.holding(seen.mine, seen.state, market, site.dex);
  // What the pool holds against the order: the most that one reducing fill takes of it.
  const reducing = seen.theirHolding && (seen.theirHolding.side === SIDE.long) === buys ? seen.theirHolding.effective : 0n;
  const crosses = reducing > 0n && reducing < (amount ?? held?.effective ?? 0n);
  const earlier = seen.looks;
  if (check.length) seen = await read(check).catch(error => { throw Object.assign(error, crosses && {takes: reducing}); });
  const {mine, state, theirHolding, old} = seen;
  const before = need(line.holding(mine, state, market, site.dex), 'the position is not of this market');
  if (before.effective === 0n) throw refusal('the position is worth no contract: it cannot be sold, clear it');
  // A limit of 0 is none.
  if (!limit) throw new Error('a close needs a price limit (--limit): the fill includes the spread of the pool, and only the limit bounds it');
  const quantity = amount ?? before.effective;
  if (quantity <= 0n || quantity > before.effective) throw new Error(`the position is worth ${before.effective} contracts`);
  const {expected, most, mode} = await line.plan(node, pool, {state, before, theirs: theirHolding, order: {buys, quantity}});
  if (most !== null && quantity > most) {
    if (most === 0n) throw refusal('the pool takes nothing of this position now: wait, or let the market end');
    // The smaller amount is named only if it passes all of this itself.
    await closeNow(site, node, wallet, {portfolio, limit, amount: most}, found);
    throw refusal(`the pool takes ${most} of these ${quantity} contracts now: name --amount ${most}, or wait`, {takes: most});
  }
  const parts = line.fills(theirHolding, {buys, quantity});
  const takerWithout = closed => ({...taker, legs: taker.legs.filter(l => !closed.has(l.market))});
  const trades = (closed, worst = limit) => parts.map(part => line.trade(site, pool, {wallet, market, buys, quantity: part,
    limit: worst, mode, taker: takerWithout(closed)}));
  const refreshes = closed => [...refresh(site, maker), ...refresh(site, takerWithout(closed))];
  const fresh = refreshes(new Set());
  const assert = (mask, values) => line.assert(pool, portfolio, mask, values);
  const without = (closed, worst) => [assert(AROUND_TRADE.before, before), ...trades(closed, worst),
    assert(AROUND_TRADE.after, {...expected, freeCapital: 0n})];
  // For each price account the newest look that was read. The pool's own goes ahead of the close whether or not the node
  // took it behind the other steps.
  const looks = newestLooks(earlier, seen.looks);
  const ofPool = check.length ? looks.get(pool.price) : undefined;
  const look = ofPool && !ofPool.pyth ? ofPool : null;
  // Two different answers. A look that the node refuses by itself can stand in no transaction: then the matcher's rule
  // decides, which takes the close on the mark once the last recorded look is older than its window.
  const sourceless = Boolean(look) && (await node.simulate([look.instruction], wallet, [])).code !== null;
  const lookable = Boolean(look) && !sourceless;
  const taken = seen.steps.map(step => (step.price ? looks.get(step.price) : step));
  const ahead = !lookable || taken.includes(look) ? taken : [look, ...taken];
  const reducing_ = check.length > 0 && !line.adds(theirHolding, {buys, quantity});
  // Every body that may be signed, the one that holds the assertions first. A close that only reduces can go without
  // them, since the trade itself holds the quantity, the price limit and "only reduce".
  const bodies = [{body: without}, ...(reducing_ ? [{body: trades, unasserted: true}] : [])];
  // A table that is not in use is one way less to fit, and nothing else.
  const table = check.length && site.lookupTable ? await tableAt(node, site.lookupTable) : null;
  // What goes ahead of the close: the steps of every market, or of this close's own alone, each with the record and the
  // crank or as the look alone. Another market on the same price account has its record and crank beside this one's: they
  // are not this close's own.
  const own = steps => steps.filter(step => step.market === market || step.price === pool.price);
  const prefixesOf = steps => [steps, looksOf(steps), own(steps), looksOf(own(steps))];
  const unlooked = ahead.filter(step => step !== look);
  // Every packet of this close is put together here.
  const packet = (prefix, ...rest) => [...instructionsOf(prefix), ...rest.flat()];
  const search = async (forms, rest, addresses) => {
    const candidates = prefixes => forms.flatMap(form => prefixes.flatMap(prefix => [undefined, ...(table ? [[table]] : [])]
      .map(tables => ({...form, prefix, tables}))));
    const fitting = list => list.filter(one => fits(packet(one.prefix, check, fresh, one.body(new Set())), wallet, 0, one.tables));
    // The close's own look is never given up for the sake of another step: it goes without it only where no form holds it.
    let list = candidates(lookable ? prefixesOf(ahead) : [...prefixesOf(ahead), []]);
    let held = fitting(list);
    let oversized = held.length < list.length;
    if (lookable && !held.length) {
      list = candidates([...prefixesOf(unlooked), []]);
      held = fitting(list);
    }
    let first;
    const asked = new Set();
    for (const one of held) {
      // the same packet is not asked twice where two forms differ only in what is not simulated
      const wire = JSON.stringify([one.prefix.map(ix => ahead.indexOf(ix)), Boolean(one.tables)]);
      if (asked.has(wire)) continue;
      asked.add(wire);
      const answer = {...one, ...await node.simulate(packet(one.prefix, rest), wallet, addresses, one.tables)};
      if (answer.code === null) return answer;
      first ??= answer;
    }
    return first ? {...first, oversized} : {...forms[0], prefix: [], code: TOO_LARGE, accounts: [], oversized};
  };
  const tried = await search(bodies, [...check, ...fresh, ...trades(new Set())], [portfolio, market]);
  const {tables} = tried;
  const steps = packet(tried.prefix, check);
  if (tried.code !== null) {
    // The same order at any price tells whether the named limit alone stands in the way. It is only simulated, without the
    // assertions that would be signed beside it, so that their size does not hide the answer.
    const alone = worst => search([{body: closed => trades(closed, worst)}], [...check, ...fresh, ...trades(new Set(), worst)],
      [portfolio]);
    if ((await alone(buys ? ANY_PRICE : 1n)).code === null && (await alone(limit)).code !== null) {
      throw refusal(`your price limit of ${limit} refuses this close: the pool ${buys ? 'asks more' : 'pays less'} now. `
        + 'Nothing is sent and the limit stays as you named it: name another --limit, or wait');
    }
    // No smaller transaction helps where the refusal lasts.
    if (!old && line.lasts?.(tried.code, state)) throw refusal(line.declines(tried.code, state));
    if (tried.oversized) {
      throw refusal(`this close does not fit in one transaction with ${sourceless ? 'the price steps' : 'the new look of the pool price'}: `
        + 'name a lookup table of this market (`lookup-table` makes one, "lookupTable" in the configuration)'
        + (parts.length > 1 ? `, or close no more than ${parts[0]} contracts (--amount)` : ''));
    }
    const declined = old ?? line.declines(tried.code, state) ?? `the trade is refused (${tried.code}): the price limit, or the pool takes nothing now`;
    throw forNow(sourceless ? `no new look of the pool price can be taken now, and without one: ${declined}` : declined,
      parts.length > 1 ? {takes: parts[0]} : undefined);
  }
  const leavesOf = ({accounts}) => {
    const [mineThen, stateThen] = [0, 1].map(i => ({owner: site.core, data: need(accounts[i], 'the simulated trade does not show what it leaves')}));
    return line.holding(portfolioAfter(site, mineThen), line.readMarket(stateThen, site.core), market, site.dex);
  };
  const after = leavesOf(tried);
  if (after.side !== expected.side || after.quantity !== expected.quantity) {
    // What the pool takes is told only of a simulation that itself holds the position against `before` ahead of the trade.
    const bound = await node.simulate([...steps, ...fresh, ...(tried.unasserted ? [] : [assert(AROUND_TRADE.before, before)]),
      ...trades(new Set())], wallet, [portfolio, market], tables);
    if (bound.code !== null) throw refusal('the position or the price moved in between: nothing is signed, ask again');
    const left = leavesOf(bound);
    const takes = before.effective - left.effective;
    // Never more than was asked for.
    if (takes <= 0n || takes >= quantity) throw refusal('the trade does not come out as told: nothing is signed, ask again');
    throw refusal(`the pool takes ${takes} of these ${quantity} contracts now: name --amount ${takes}, or wait`, {takes});
  }
  const bare = sourceless || (lookable && !tried.prefix.includes(look));
  return Object.assign([...steps, ...fresh, ...tried.body(new Set())],
    {market, steps, refreshes, body: tried.body, clears: expected.side === SIDE.none,
      adds: line.adds(theirHolding, {buys, quantity}), ...(tables && {tables}),
      ...(bare && {unlooked: `${sourceless ? 'no new look of the pool price can be taken now' : 'no form of this close holds a new look'}`
        + ': the pool goes by the last recorded one, and prices on the mark once that is older than 150 slots'}),
      // What still holds the trade where no assertion does.
      ...(tried.unasserted && {binds: [`at most ${quantity} contracts`, `no price worse than ${limit}`,
        'only reduces: never past flat', 'no trading fee: Core charges none for closing']})});
}

/**
 * A close, or, where only the price stands in its way, the price steps alone: each brings the mark nearer to its source,
 * whoever sends it. `closesNothing` of what it returns says why.
 */
async function close(site, node, wallet, args, found) {
  try {
    return await closeNow(site, node, wallet, args, found);
  } catch (error) {
    if (!error.forNow) throw error;
    // Where the part that only reduces the pool passes by itself, that amount is named.
    if (error.takes) {
      const passes = await closeNow(site, node, wallet, {...args, amount: error.takes}, found).then(() => true, () => false);
      if (passes) throw refusal(`the pool takes ${error.takes} of these contracts now: name --amount ${error.takes}, or wait`, {takes: error.takes});
    }
    const taker = await portfolioOf(site, node, args.portfolio, wallet);
    const maker = await portfolioOf(site, node, found.pool.portfolio);
    const {steps, old} = await pricesFor(site, node, wallet, [maker, taker], marketOf(found));
    // With no price that the programs take, only a new observation of the source brings one.
    const observes = looksOf(steps).length > 0;
    if (!steps.length || (old && !observes) || (await node.simulate(instructionsOf(steps), wallet, [])).code !== null) throw error;
    return Object.assign(instructionsOf(steps), {market: marketOf(found), closesNothing: `nothing is closed by this transaction, it only brings the price forward: `
      + `${error.message}. Send it, then send \`close\` again`});
  }
}

/** Stands for the holder while the accounts of a market's close are listed; no table carries it. */
const HOLDER = encodeBase58(Buffer.alloc(32, 7));

/** The accounts of a close of this market that a lookup table can carry: those of the pool, none of a holder's. */
export async function closeTableAddresses(site, node, wallet, found) {
  const line = lineOf(site);
  const market = marketOf(found);
  const {pool} = found;
  const source = need(await priceSource(node, pool.price), 'the market has no price account');
  const [account] = await node.load([market]);
  const state = line.readMarket(need(account, 'there is no market account'), site.core);
  const at = {adapterProgram: site.adapterProgram, adapterState: pool.adapterState, oracleAuthority: state.oracleAuth};
  const maker = await portfolioOf(site, node, pool.portfolio);
  const nothing = {marketId: 1n, side: 0, quantity: 0n, pendingProfit: 0n, freeCapital: 0n, backing: 0n, effective: 0n};
  return tableAddresses([...(source.instruction ? [source.instruction] : []),
    recordPrice({...at, adapter: pool.adapterState, feed: pool.price, format: PRICE_RECORD}),
    lp.refreshIfStale({wrapper: site.wrapper, core: site.core, market}, at), ...line.markCheck(site, pool), ...refresh(site, maker),
    line.trade(site, pool, {wallet, market, buys: true, quantity: 1n, limit: 1n, taker: {address: HOLDER, legs: [{market}]}}),
    line.assert(pool, HOLDER, AROUND_TRADE.after, nothing)], [HOLDER, wallet]);
}

/**
 * The lookup table of this market: `exists` where the one that the configuration names carries all of the market's
 * accounts, with nothing to send. Else `instructions` make and fill one, `wallet` paying `rent` lamports and holding its
 * authority, and `table` is its address for the configuration.
 */
export async function tableOfMarket(site, node, wallet, found) {
  if (!lineOf(site).markCheck(site, found.pool).length) throw new Error('lookup-table is for a market of this line');
  const addresses = await closeTableAddresses(site, node, wallet, found);
  const named = site.lookupTable ? await tableAt(node, site.lookupTable) : null;
  if (named && addresses.every(address => named.addresses.includes(address))) {
    return {table: named.key, exists: true, instructions: [], rent: 0n};
  }
  const {table, instructions} = createTable(wallet, (await node.clock()).slot - 1n, addresses);
  return {table, exists: false, instructions, rent: await node.rent(tableSize(addresses.length))};
}

export const PORTFOLIO_COMMANDS = {
  /** A lookup table of this market's accounts, for a close that no packet holds without one. Anyone makes one. */
  async 'lookup-table'(site, node, wallet, args, found) {
    const made = await tableOfMarket(site, node, wallet, found);
    if (made.exists) throw refusal(`the table ${made.table} of the configuration carries all accounts of this market already`);
    return made.instructions;
  },
  async withdraw(site, node, wallet, {portfolio, amount, destination}) {
    const found = await portfolioOf(site, node, portfolio, wallet);
    let out = amount;
    let prices;
    if (out === undefined) {
      const now = await refreshed(site, node, wallet, [found], [portfolio]);
      if (now.code !== null) throw refusal(now.old ?? unrefreshed(now.code));
      out = withdrawable(portfolioAfter(site, now.accounts[0]));
      prices = now;
    }
    const {steps, old} = prices ?? await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, [...refresh(site, found), lineOf(site).withdraw(site, {portfolio, owner: wallet,
      destination: destination ?? tokenAccountOf(wallet, site.quoteMint), amount: out, markets: found.legs.map(leg => leg.market)})], old);
  },
  close,
  async clear(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    const held = await portfolioOf(site, node, portfolio);
    const others = {...held, legs: held.legs.filter(leg => leg.market !== market)};
    const {steps, old} = await pricesFor(site, node, wallet, [held], market);
    const first = instructionsOf(steps);
    const {instructions} = await withRefreshes(node, wallet, [...refresh(site, others), ...refresh(site, held)],
      [core.clearPosition({core: site.core, market, portfolio})], [], first);
    return withPrices(site, node, wallet, steps, instructions.filter(ix => !first.includes(ix)), old);
  },
  /** Anyone may refresh a portfolio: its loss is what a winner's unpaid gain waits for. */
  async refresh(site, node, wallet, {portfolio}) {
    const found = await portfolioOf(site, node, portfolio);
    const {steps, old} = await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, refresh(site, found), old);
  },
  async liquidate(site, node, wallet, {portfolio}) {
    const found = await portfolioOf(site, node, portfolio);
    const {steps, old} = await pricesFor(site, node, wallet, [found]);
    return withPrices(site, node, wallet, steps, [liquidation(site, found)], old);
  },
  async claim(site, node, wallet, {portfolio}, found) {
    const market = marketOf(found);
    const {legs} = await ownPortfolio(site, node, portfolio);
    const marketId = found.pool.record?.marketId;
    const leg = need(legs.find(l => l.market === market && (marketId === undefined || l.marketId === marketId)), 'there is nothing to claim in this market');
    return [core.claimResolved({core: site.core, market, portfolio, place: leg.place})];
  },
  'wind-down': async (site, node, wallet, args, found) => [core.startWindDown({core: site.core, market: marketOf(found)})],
  resolve: async (site, node, wallet, args, found) => [core.resolveMarket({core: site.core, market: marketOf(found)})],
};
