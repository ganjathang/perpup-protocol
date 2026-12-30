// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The closes of one portfolio in several markets, one for each coin's configuration. All that only reduce their pool share
// one packet; each that adds to its pool has its own. Every packet carries its own assertions.
import {exitInstructions} from './exits.mjs';
import {fits} from './packet.mjs';
import {again} from './reads.mjs';

const once = instructions => [...new Map(instructions.map(ix => [JSON.stringify([ix.programId, ix.keys, ix.data.toString('hex')]), ix])).values()];

/**
 * `{packets, open}` for the whole position in each of `sites`, the price limit of `sites[i]` in `limits[i]`. A packet is
 * `{closes: [{site, market, limit}], instructions, closesNothing?}`; `open` names the markets without a position, which
 * get none. The packets are sent in this order: each names the positions that are left once those before it have
 * landed; where one does not land, the rest is asked again. A close that does not fit beside the others, or that the
 * node does not take there, has its own packet.
 */
export async function closePackets(sites, node, wallet, {portfolio, limits}) {
  const built = [];
  const none = [];
  for (const [i, site] of sites.entries()) {
    try {
      const ix = await again(node, () => exitInstructions(site, node, wallet, 'close', {portfolio, limit: limits[i]}));
      built.push({site, ix, market: ix.market, limit: limits[i]});
    } catch (error) {
      if (!error.noPosition) throw error;
      none.push({site, market: error.market, error});
    }
  }
  if (!built.length) throw none[0].error;
  // A packet of closes, after the positions in `gone` were closed by packets before it.
  const packet = (parts, gone) => {
    const closed = new Set(gone);
    const bodies = [];
    for (const {ix} of parts) {
      bodies.push(...ix.body(closed));
      if (ix.clears) closed.add(ix.market);
    }
    const ahead = [...parts.flatMap(({ix}) => ix.steps), ...parts.flatMap(({ix}) => ix.refreshes(gone))];
    return {instructions: [...once(ahead), ...bodies], closed};
  };
  // What only reduces goes first: it frees margin.
  const reducing = built.filter(one => one.ix.body && !one.ix.adds);
  const same = (a, b) => ['core', 'wrapper', 'matcherProgram'].every(name => a[name] === b[name]);
  const shared = [];
  const apart = [];
  for (const one of reducing) {
    const {instructions} = packet([...shared, one], new Set());
    const passes = !shared.length || (same(shared[0].site, one.site)
      && fits(instructions, wallet) && (await node.simulate(instructions, wallet, [])).code === null);
    (passes ? shared : apart).push(one);
  }
  const packets = [];
  let gone = new Set();
  for (const parts of [shared, ...apart.map(one => [one]), ...built.filter(one => !reducing.includes(one)).map(one => [one])]) {
    if (!parts.length) continue;
    const [{ix}] = parts;
    const {instructions, closed} = ix.body ? packet(parts, gone) : {instructions: [...ix], closed: gone};
    const unlooked = parts.find(one => one.ix.unlooked)?.ix.unlooked;
    packets.push({closes: parts.map(({site, market, limit}) => ({site, market, limit})), instructions, ...(unlooked && {unlooked}),
      ...(ix.closesNothing && {closesNothing: ix.closesNothing}), ...(ix.tables && {tables: ix.tables}), ...(ix.binds && {binds: ix.binds})});
    gone = closed;
  }
  return {packets, open: none.map(({site, market}) => ({site, market}))};
}
