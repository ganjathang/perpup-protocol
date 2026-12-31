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

/**
 * The sources of the price accounts at `keys`: a map of each key whose account is a price record to
 * `{pyth, record, instruction, pools, slot}`, `instruction` being null where a pool cannot be read. The records are read
 * first, then every pool that they name, all in one answer of the node. What depends on a pool, the address of its bin
 * array, is taken from that answer, and `slot` is its slot (that of the records where there is no pool to read).
 */
export async function priceSources(node, keys) {
  const found = new Map();
  if (!keys.length) return found;
  const accounts = await node.load(keys);
  const records = keys.flatMap((key, i) => {
    const account = accounts[i];
    if (account?.data.length !== PRICE_SIZE) return [];
    const record = fields(RECORD, account.data);
    const sources = record.kind === 2 ? [] : [[record.sourceA, record.venueA],
      ...(record.kind === 1 ? [[record.sourceB, record.venueB]] : [])];
    return [{key, record, sources, priceProgram: account.owner}];
  });
  const addresses = [...new Set(records.flatMap(({sources}) => sources.map(([address]) => address)))];
  const read = addresses.length ? await node.load(addresses) : [];
  const at = new Map(addresses.map((address, i) => [address, read[i]]));
  for (const {key, record, sources, priceProgram} of records) {
    const pyth = record.kind === 2;
    const pools = sources.map(([address, venue]) => {
      const account = at.get(address);
      return account && {address, venue, owner: account.owner, data: account.data};
    });
    const slot = (addresses.length ? read.slot : accounts.slot) ?? 0n;
    if (pools.some(pool => !pool || !poolAccounts(pool))) {
      found.set(key, {pyth, record, instruction: null, slot});
      continue;
    }
    const named = {priceProgram, price: key};
    const instruction = pyth ? refreshPyth({...named, source: record.sourceA})
      : refreshPrice({...named, pool: pools[0], hop: pools[1]});
    found.set(key, {pyth, record, instruction, pools, slot});
  }
  return found;
}

/** `priceSources` for the one price account at `key`, or null when it is no price record. */
export const priceSource = async (node, key) => (await priceSources(node, [key])).get(key) ?? null;

/**
 * A look travels as `{price, instruction, slot, pyth}`: the price account, the step of its source and the slot of the
 * reading that it was built from. Every other step is `{market, instruction}`. What a step is, is told by these names and
 * never by the shape of its instruction.
 */
export const instructionsOf = steps => steps.map(step => step.instruction);
/** The looks among the steps: those of the price sources, without the records and the cranks. */
export const looksOf = steps => steps.filter(step => step.price);

/** For each price account the look of the newest slot among all that are given; of two of one slot the later. */
export function newestLooks(...maps) {
  const newest = new Map();
  for (const looks of maps) {
    for (const [price, look] of looks) if (!newest.has(price) || look.slot >= newest.get(price).slot) newest.set(price, look);
  }
  return newest;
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
 * `{steps, looks, old}` for the active markets of `markets` (each `{address, ...readMarket}`): the steps that go ahead of
 * whatever needs their price, the looks that were built, whether or not the node takes them, by price account, and why a
 * price cannot be had, or null. `own` is the market a command is about, `also` a price account whose look is wanted in any
 * case. All looks are built from one reading (`priceSources`), one for each price account.
 */
export async function priceSteps(site, node, wallet, markets, own, also) {
  const steps = [];
  const reasons = [];
  const active = markets.filter(market => market.state === 'active');
  const clock = active.length ? await node.clock() : null;
  const priced = [];
  for (const market of active) {
    if (market.address !== own && clock.slot - market.lastOracleSlot <= OTHERS_AFTER_SLOTS) continue;
    const adapter = await adapterOf(site, node, market.address, market);
    if (adapter) priced.push({market, adapter});
  }
  const sources = await priceSources(node, [...new Set([...priced.map(({adapter}) => adapter.feedAccount), ...(also ? [also] : [])])]);
  const looks = new Map([...sources].filter(([, source]) => source.instruction)
    .map(([price, {instruction, slot, pyth}]) => [price, {price, instruction, slot, pyth}]));
  const takes = async instruction => (await node.simulate([...instructionsOf(steps), instruction], wallet, [])).code === null;
  for (const {market, adapter} of priced) {
    const source = sources.get(adapter.feedAccount);
    if (!source) continue;
    // markets on one price account share the look of it: what one packet holds once, it does not hold twice
    const look = looks.get(adapter.feedAccount);
    if (look && !steps.includes(look) && await takes(look.instruction)) steps.push(look);
    const at = {adapterProgram: site.adapterProgram, adapterState: adapter.address, oracleAuthority: market.oracleAuth};
    let current = false;
    for (const instruction of [recordPrice({...at, adapter: adapter.address, feed: adapter.feedAccount, format: PRICE_RECORD}),
      lp.refreshIfStale({wrapper: site.wrapper, core: site.core, market: market.address}, at)]) {
      current = await takes(instruction);
      if (current) steps.push({market: market.address, instruction});
    }
    if (!current) {
      const reason = await tooOld(node, source, market.address, clock.now);
      if (reason) reasons.push(reason);
    }
  }
  return {steps, looks, old: reasons.join('; ') || null};
}
