// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// What brings a market to a current price, with no service and no keeper: the price source's own instruction (the pool
// price program's look, or its reading of the Pyth push account), the Adapter's record of the publication and the
// crank. Anyone may send all three. Each is kept only where the node takes it behind the ones before it, so that a
// source that cannot be read blocks nothing that the stored price still allows.
import {policyConstants} from '../sources/policy/commitment.mjs';
import {ADAPTER_SIZE, readAdapter} from './adapter-accounts.mjs';
import {oracleAuthorityAddress} from './addresses.mjs';
import {recordPrice} from './instructions/adapter.mjs';
import * as lp from './instructions/lp.mjs';
import {binArrayAddress, depthAccounts, poolAccounts, quoteAmount, quoteDepth, VENUE, refreshPrice, refreshPyth} from './instructions/price.mjs';
import {fields} from './records.mjs';

const POLICY = Object.fromEntries(policyConstants().map(([name, value]) => [name, BigInt(value)]));
export const PRICE_SIZE = 304;
/** The Adapter's format of a price account's record. */
export const PRICE_RECORD = 1;
/**
 * A market other than the one a command is about gets no steps while its price is younger than this many slots: every
 * step costs accounts of the packet.
 */
export const OTHERS_AFTER_SLOTS = 64n;

const RECORD = {magic: ['u64', 0], kind: ['u8', 8], publishTime: ['i64', 93], sourceA: ['key', 136], sourceB: ['key', 168],
  venueA: ['u8', 233], venueB: ['u8', 234], flags: ['u8', 9], depth: ['u8', 235], hopDepth: ['u8', 236]};
const PYTH_PUBLISHED = {publishTime: ['i64', 93]};

/** The price account at `key` with the instruction of its source, or null when the account is no price record. */
export async function priceSource(node, key) {
  const [account] = await node.load([key]);
  if (account?.data.length !== PRICE_SIZE) return null;
  const record = fields(RECORD, account.data);
  const pyth = record.kind === 2;
  const sources = pyth ? [] : [[record.sourceA, record.venueA],
    ...(record.kind === 1 ? [[record.sourceB, record.venueB]] : [])];
  const pools = [];
  for (const [address, venue] of sources) {
    const [found] = await node.load([address]);
    const pool = found && {address, venue, owner: found.owner, data: found.data};
    if (!pool || !poolAccounts(pool)) return {pyth, record, instruction: null};
    pools.push(pool);
  }
  const at = {priceProgram: account.owner, price: key};
  const instruction = pyth ? refreshPyth({...at, source: record.sourceA})
    : refreshPrice({...at, pool: pools[0], hop: pools[1]});
  return {pyth, record, instruction, pools};
}

/**
 * For each pool of the price account at `key`: the depth that the program compares now (`depth`), the quote that stands there
 * (`amount`, which can be more) and the least that the account asks, all in raw units of the pool's quote, the least 0n
 * for none. Empty for a Pyth source and where the account or a pool cannot be
 * read.
 */
export async function depthsOf(node, key) {
  // a DLMM pool whose price moves into another bin array between the two reads is found again, twice at most
  for (let attempt = 0; attempt < 3; attempt++) {
    const source = await priceSource(node, key);
    if (!source?.instruction || source.pyth) return [];
    // Fees stand in a pool and holdings in its vaults: a collection moves both, so one read takes every pool with the
    // accounts that its depth is read from. A Whirlpool's depth comes from the pool alone.
    const places = source.pools.map(pool => [pool.address, ...depthAccounts(pool)]);
    const addresses = places.flat();
    const accounts = await node.load(addresses);
    const read = accounts.map((account, at) => account && {address: addresses[at], owner: account.owner, data: account.data});
    const pools = source.pools.map(({venue}, place) => {
      const [found, ...held] = read.splice(0, places[place].length);
      return {pool: found && {...found, venue}, asked: places[place].slice(1), held};
    });
    // before a missing account: the array that was asked for may be gone because the price has left it
    const moved = pools.some(({pool, asked}) =>
      pool?.venue === VENUE.meteoraDlmm && poolAccounts(pool) && binArrayAddress(pool) !== asked[0]);
    if (moved) continue;
    if (accounts.some(account => !account)) return [];
    return pools.map(({pool, held}, place) => {
      const exponent = [source.record.depth, source.record.hopDepth][place];
      // bit 0 of the flags says for the first pool, bit 1 for the hop, that the quote is the pool's first token
      const quoteFirst = (source.record.flags >> place & 1) === 1;
      return {pool: pool.address, depth: quoteDepth(pool, quoteFirst, held), amount: quoteAmount(pool, quoteFirst, held),
        minimum: exponent ? 1n << BigInt(exponent) : 0n};
    });
  }
  return [];
}

/** `depthsOf` in words, one line for each pool. */
export const depthLines = depths => depths.map(({pool, depth, minimum}) =>
  `pool ${pool}: depth now ${depth}, least ${minimum || 'none'}${depth < minimum ? ': below it, no price until depth returns' : ''}`);

/** Whether two instructions are the same in all that they say: the program, the data and each account with its use. */
const identical = (one, other) => one.programId === other.programId && one.data.equals(other.data)
  && one.keys.length === other.keys.length && one.keys.every((meta, i) => meta.pubkey === other.keys[i].pubkey
    && meta.isSigner === other.keys[i].isSigner && meta.isWritable === other.keys[i].isWritable);

/** Why the source gives no price that the programs take, or null. */
async function tooOld(node, source, market, now) {
  let published = source.record.publishTime;
  if (source.pyth) {
    // The push account is what the reader would copy: it is what has to be young enough.
    const [push] = await node.load([source.record.sourceA]);
    if (push) published = fields(PYTH_PUBLISHED, push.data).publishTime;
  }
  const limit = source.pyth ? POLICY.PYTH_MAX_AGE_SECONDS : POLICY.EVIDENCE_MAX_AGE_SECONDS;
  const age = now - published;
  if (age <= limit) return null;
  return source.pyth
    ? `the Pyth price of the market ${market} was published ${age} s ago and the programs take at most ${limit} s: wait for `
      + 'the next publication of Pyth and send again'
    : `the price of the market ${market} was last published ${age} s ago and the programs take at most ${limit} s: send `
      + '`price` with the configuration of its coin, some seconds apart, until the pool price publishes again: after a '
      + 'pause with the fifth look, and additions are taken from the ninth';
}

/** The Adapter of the market: the one whose authority the market names. */
async function adapterOf(site, node, address, market) {
  for (const found of await node.list(site.adapterProgram, ADAPTER_SIZE, 40, address)) {
    const adapter = readAdapter(found, site.adapterProgram);
    if (adapter && oracleAuthorityAddress(site.adapterProgram, found.address) === market.oracleAuth) {
      return {...adapter, address: found.address};
    }
  }
  return null;
}

/**
 * `{steps, old}` for the active markets of `markets` (each `{address, ...readMarket}`): the instructions that go ahead of
 * whatever needs their price, and why a price cannot be had, or null. `own` is the market a command is about.
 */
export async function priceSteps(site, node, wallet, markets, own) {
  const steps = [];
  const reasons = [];
  const active = markets.filter(market => market.state === 'active');
  if (!active.length) return {steps, old: null};
  const {slot, now} = await node.clock();
  const takes = async instruction => (await node.simulate([...steps, instruction], wallet, [])).code === null;
  for (const market of active) {
    if (market.address !== own && slot - market.lastOracleSlot <= OTHERS_AFTER_SLOTS) continue;
    const adapter = await adapterOf(site, node, market.address, market);
    const source = adapter && await priceSource(node, adapter.feedAccount);
    if (!source) continue;
    // markets on one price account share the look of it: what one packet holds once, it does not hold twice
    const {instruction} = source;
    if (instruction && !steps.some(step => identical(step, instruction)) && await takes(instruction)) steps.push(instruction);
    const at = {adapterProgram: site.adapterProgram, adapterState: adapter.address, oracleAuthority: market.oracleAuth};
    let current = false;
    for (const instruction of [recordPrice({...at, adapter: adapter.address, feed: adapter.feedAccount, format: PRICE_RECORD}),
      lp.refreshIfStale({wrapper: site.wrapper, core: site.core, market: market.address}, at)]) {
      current = await takes(instruction);
      if (current) steps.push(instruction);
    }
    if (!current) {
      const reason = await tooOld(node, source, market.address, now);
      if (reason) reasons.push(reason);
    }
  }
  return {steps, old: reasons.join('; ') || null};
}
