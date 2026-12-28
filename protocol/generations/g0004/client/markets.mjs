// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import {SYSTEM_PROGRAM, configAddress, mintRefAddress, poolAddress, reservedMarketAddress} from './addresses.mjs';
import {decodeAccount} from '../../g0003/client/accounts.mjs';
import {isKey} from './bytes.mjs';
import {readMarket} from './core-accounts.mjs';
import {curvesOf, decodeConfig, listedCurve, offerOf} from './curve-accounts.mjs';
import {deploymentOf} from './deployments.mjs';
import {POOL_SIZE, readPool} from './graduation.mjs';
import {POS_SCALE} from './matcher.mjs';
import {asFound} from './pool-values.mjs';
import {Incomplete, again, present} from './reads.mjs';

const COIN_AT = 16;
const CURVE_PHASE = ['open', 'frozen', 'graduated'];

export const isCurrent = site => site.layout === 'g0004' || Boolean(site.terms);

function poolAt(site, address, account) {
  const pool = readPool(account, site.wrapper);
  if (!pool || pool.mint !== site.mint || poolAddress(site.wrapper, pool.curve, pool.epoch) !== address
      || reservedMarketAddress(site.wrapper, address, pool.number) !== pool.market) {
    throw new Incomplete(`the node returned an invalid pool at ${address}`);
  }
  return {...pool, address};
}

async function marketRecords(site, node) {
  const curves = await curvesOf(node, site.curve, site.mint);
  const pools = (await node.list(site.wrapper, POOL_SIZE, COIN_AT, site.mint)).map(account => poolAt(site, account.address, account));
  const byCurve = new Map(curves.map(curve => [curve.address, curve]));
  const missing = pools.filter(pool => !byCurve.has(pool.curve)).map(pool => pool.curve);
  if (missing.length) {
    const accounts = await node.load(missing);
    for (const [i, address] of missing.entries()) {
      byCurve.set(address, listedCurve(site.curve, site.mint, {address, ...present(accounts[i], `the curve ${address}`)}));
    }
  }
  const byPool = new Map(pools.map(pool => [pool.curve, pool]));
  const unlisted = [...byCurve.values()].filter(curve => curve.phase === 2 && !byPool.has(curve.address));
  if (unlisted.length) {
    const accounts = await node.load(unlisted.map(curve => curve.pool));
    for (const [i, curve] of unlisted.entries()) {
      byPool.set(curve.address, poolAt(site, curve.pool, present(accounts[i], `the pool ${curve.pool}`)));
    }
  }
  return [...byCurve.keys()].sort().map(address => {
    const curve = byCurve.get(address);
    const pool = byPool.get(address);
    if (pool && (curve.phase !== 2 || pool.curve !== address || pool.mint !== curve.mint || pool.epoch !== curve.epoch
        || pool.address !== curve.pool || pool.shareMint !== curve.shareMint || pool.market !== curve.market || pool.release !== curve.release)) {
      throw new Incomplete(`the records of curve ${address} and pool ${pool.address} disagree`);
    }
    const {coin, ...terms} = offerOf(curve);
    return {coin, terms, offer: curve.offer, epoch: curve.epoch, curve: address, curvePhase: CURVE_PHASE[curve.phase],
      reserveUsdcBaseUnits: curve.reserve, pool: pool?.address ?? null, market: pool?.market ?? null, poolRecord: pool};
  });
}

/** The current offer and epoch selected by an address, configured terms, or a coin with only one listed market. */
export async function selectMarket(site, node, market) {
  if (!isCurrent(site)) {
    if (market !== undefined) throw new Error('--market requires a g0004 configuration');
    return site;
  }
  if (market === undefined && site.terms) return site;
  if (market !== undefined && !isKey(market)) throw new Error('Expected an address for --market.');
  const rows = await again(node, () => marketRecords(site, node));
  const matches = market === undefined ? rows : rows.filter(row => [row.curve, row.pool, row.market].includes(market));
  if (matches.length === 1) {
    const [{terms, epoch}] = matches;
    return {...site, terms, epoch};
  }
  const why = rows.length === 0 ? 'there are no markets for this coin'
    : market === undefined ? 'this coin has several markets; name one with --market'
    : `no single market of this coin matches ${market}`;
  const list = rows.map(row => `${row.curve} (epoch ${row.epoch}, target ${row.terms.target}, curve fee ${row.terms.curveFee} bps, `
    + `trading fee ${row.terms.tradingFee} bps${row.pool ? `, pool ${row.pool}, Core market ${row.market}` : ''})`);
  throw new Error([why, ...list].join('\n'));
}

export const listedMarkets = (site, node) => again(node, () => marketRecords(site, node));

async function coinDepth(site, node) {
  const [config] = await node.load([configAddress(site.register)]);
  if (!config) return null;
  if (config.owner !== site.register) throw new Error('the config has a different owner');
  const {head} = decodeConfig(config.data);
  if (head === SYSTEM_PROGRAM) return null;
  const [account] = await node.load([head]);
  if (present(account, 'the current release').owner !== site.register) throw new Error('the current release has a different owner');
  const {feedProgram} = decodeAccount('release', account.data);
  const [reference] = await node.load([mintRefAddress(feedProgram, site.mint)]);
  if (!reference) return null;
  if (reference.owner !== feedProgram) throw new Error('the coin reference has a different owner');
  const {mint, hasHistory, depthA, depthB, refPostedSlot} = decodeAccount('mintRef', reference.data);
  if (mint !== site.mint) throw new Error('the reference names a different coin');
  return hasHistory === 1 ? {depthUsdcBaseUnits: depthA + depthB, depthPostedSlot: refPostedSlot} : null;
}

/** All curves and pools of the coin, with active Core ceilings beside the coin's last published depth. */
export const marketsOf = (site, node) => again(node, async () => {
  if (deploymentOf(site) !== 'current') throw new Error('markets requires a g0004 configuration');
  const records = await marketRecords(site, node);
  const pools = records.filter(row => row.poolRecord);
  const accounts = await node.load(pools.map(row => row.market));
  const byMarket = new Map(pools.map((row, i) => [row.market, readMarket(accounts[i], site.core)]));
  let notional = 0n;
  const markets = records.map(({poolRecord, ...row}) => {
    if (!poolRecord) return row;
    const market = asFound({pool: poolRecord, dex: site.dex}, byMarket.get(row.market));
    if (market.state === 'malformed' || (market.state !== 'gone' && (market.bufferAuth !== row.pool || market.tradeFeeBps !== row.terms.tradingFee))) {
      throw new Incomplete(`the Core market ${row.market} does not match pool ${row.pool}`);
    }
    if (market.state === 'active') {
      notional += market.maxOi * market.markPrice;
    }
    return {...row, marketState: market.state, ceilingContracts: market.maxOi ?? null, markPrice: market.markPrice ?? null, unit: poolRecord.unit,
      graduationDepthUsdcBaseUnits: poolRecord.graduationDepth};
  });
  const depth = await coinDepth(site, node);
  return {coin: site.mint, totalCeilingUsdcBaseUnits: notional / POS_SCALE,
    depthUsdcBaseUnits: depth?.depthUsdcBaseUnits ?? null, depthPostedSlot: depth?.depthPostedSlot ?? null, markets};
});
