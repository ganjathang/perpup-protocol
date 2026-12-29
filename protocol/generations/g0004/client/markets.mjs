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
import {readRelease, releaseMismatch} from './site.mjs';

const COIN_AT = 16;
const CURVE_PHASE = ['open', 'frozen', 'graduated'];

export const isCurrent = site => site.layout === 'g0004' || Boolean(site.terms);

function poolAt(coin, wrapper, address, pool) {
  if (!pool || pool.mint !== coin || poolAddress(wrapper, pool.curve, pool.epoch) !== address
      || reservedMarketAddress(wrapper, address, pool.number) !== pool.market) {
    throw new Incomplete(`the node returned an invalid pool at ${address}`);
  }
  return {...pool, address};
}

function checkPool(curve, pool) {
  if (curve.phase !== 2 || pool.curve !== curve.address || pool.mint !== curve.mint || pool.epoch !== curve.epoch
      || pool.address !== curve.pool || pool.shareMint !== curve.shareMint || pool.market !== curve.market || pool.release !== curve.release) {
    throw new Incomplete(`the records of curve ${curve.address} and pool ${pool.address} disagree`);
  }
}

function otherRelease(site, curve, release) {
  if (!release || !releaseMismatch(site, release)) return null;
  if (curve.phase === 2 && poolAddress(release.wrapper, curve.address, curve.epoch) !== curve.pool) {
    throw new Incomplete(`the pool address in curve ${curve.address} disagrees with its release`);
  }
  return release;
}

export const otherReleaseRow = (curve, {wrapper}) => ({
  marketState: 'other release', release: curve.release, wrapper,
  pool: curve.phase === 2 ? curve.pool : null, market: curve.phase === 2 ? curve.market : null,
});

async function marketRecords(site, node) {
  const curves = await curvesOf(node, site.curve, site.mint);
  const pools = (await node.list(site.wrapper, POOL_SIZE, COIN_AT, site.mint))
    .map(account => poolAt(site.mint, site.wrapper, account.address, readPool(account, site.wrapper)));
  const byCurve = new Map(curves.map(curve => [curve.address, curve]));
  const missing = pools.filter(pool => !byCurve.has(pool.curve)).map(pool => pool.curve);
  if (missing.length) {
    const accounts = await node.load(missing);
    for (const [i, address] of missing.entries()) {
      byCurve.set(address, listedCurve(site.curve, site.mint, {address, ...present(accounts[i], `the curve ${address}`)}));
    }
  }
  for (const pool of pools) checkPool(byCurve.get(pool.curve), pool);
  const byPool = new Map(pools.map(pool => [pool.curve, pool]));
  const releases = [...new Set([...byCurve.values()].map(curve => curve.release).filter(address => address !== SYSTEM_PROGRAM))];
  const releaseAccounts = releases.length ? await node.load(releases) : [];
  const byRelease = new Map(releases.map((address, i) => [address, readRelease(site, present(releaseAccounts[i], `the release ${address}`))]));
  const foreign = new Map([...byCurve.values()].map(curve => [curve.address, otherRelease(site, curve, byRelease.get(curve.release))]));
  const unlisted = [...byCurve.values()].filter(curve => curve.phase === 2 && !foreign.get(curve.address) && !byPool.has(curve.address));
  if (unlisted.length) {
    const accounts = await node.load(unlisted.map(curve => curve.pool));
    for (const [i, curve] of unlisted.entries()) {
      const account = present(accounts[i], `the pool ${curve.pool}`);
      const pool = poolAt(site.mint, site.wrapper, curve.pool, readPool(account, site.wrapper));
      checkPool(curve, pool);
      byPool.set(curve.address, pool);
    }
  }
  return [...byCurve.keys()].sort().map(address => {
    const curve = byCurve.get(address);
    const pool = byPool.get(address);
    const release = foreign.get(address);
    const {coin, ...terms} = offerOf(curve);
    const overtaken = curve.overtaken === 1;
    return {coin, terms, offer: curve.offer, epoch: curve.epoch, curve: address,
      curvePhase: overtaken && curve.phase === 0 ? 'overtaken' : CURVE_PHASE[curve.phase], overtaken,
      reserveUsdcBaseUnits: curve.reserve, pool: pool?.address ?? null, market: pool?.market ?? null,
      ...(release ? otherReleaseRow(curve, release) : {poolRecord: pool})};
  });
}

async function namedCurve(site, node, address) {
  const noMatch = () => new Error(`no single market of this coin matches ${address}; use its curve or pool address if the Core account is closed`);
  const [account] = await node.load([address]);
  if (!account) throw noMatch();
  if (account.owner === site.curve) return listedCurve(site.curve, site.mint, {address, ...account}, {named: true});
  const core = readMarket(account, account.owner);
  const poolKey = core.bufferAuth ?? address;
  const poolAccount = poolKey === address ? account : present((await node.load([poolKey]))[0], `the pool ${poolKey}`);
  const rawPool = readPool(poolAccount, poolAccount.owner);
  if (!rawPool) throw noMatch();
  const pool = poolAt(rawPool.mint, poolAccount.owner, poolKey, rawPool);
  const [curveAccount, releaseAccount] = await node.load([pool.curve, pool.release]);
  const curve = listedCurve(site.curve, pool.mint, {address: pool.curve, ...present(curveAccount, `the curve ${pool.curve}`)});
  checkPool(curve, pool);
  const release = readRelease(site, present(releaseAccount, `the release ${pool.release}`));
  if (poolAccount.owner !== release.wrapper || (core.bufferAuth &&
      (account.owner !== release.component0 || core.dex !== release.preState || address !== pool.market || core.marketId !== pool.marketId))) {
    throw new Incomplete(`the accounts at ${address} disagree with the release or pool`);
  }
  if (pool.mint !== site.mint) {
    const kind = core.bufferAuth ? 'Core market' : 'pool';
    throw new Error(`--market ${address} is a ${kind} for coin ${pool.mint}; the configuration is for ${site.mint}`);
  }
  return curve;
}

/** The current offer and epoch selected by an address, configured terms, or a coin with only one listed market. */
export async function selectMarket(site, node, market) {
  if (!isCurrent(site)) {
    if (market !== undefined) throw new Error('--market requires a g0004 configuration');
    return site;
  }
  if (market === undefined && site.terms) return site;
  if (market !== undefined) {
    if (!isKey(market)) throw new Error('Expected an address for --market.');
    const curve = await again(node, () => namedCurve(site, node, market));
    const {coin, ...terms} = offerOf(curve);
    return {...site, terms, epoch: curve.epoch};
  }
  const rows = await again(node, () => marketRecords(site, node));
  if (rows.length === 1) {
    const [{terms, epoch}] = rows;
    return {...site, terms, epoch};
  }
  const why = rows.length === 0 ? 'there are no markets for this coin' : 'this coin has several markets; name one with --market';
  const list = rows.map(row => `${row.curve} (epoch ${row.epoch}, target ${row.terms.target}, curve fee ${row.terms.curveFee} bps, `
    + `trading fee ${row.terms.tradingFee} bps${row.overtaken ? ', overtaken' : ''}`
    + `${row.marketState ? `, ${row.marketState}` : ''}${row.pool ? `, pool ${row.pool}, Core market ${row.market}` : ''})`);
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
