// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The closes of one portfolio in several markets, one for each coin's configuration. All that only reduce their pool share
// one packet; each that adds to its pool has its own. Every packet carries its own assertions.
import {compileLegacy} from '../../../../client/lib/solana.mjs';
import {exitInstructions} from './exits.mjs';
import {pack} from './bytes.mjs';
import {again} from './reads.mjs';

/** The most bytes of a signed transaction: one signature ahead of the message. */
const PACKET_BYTES = 1232;
const SIGNATURE_BYTES = 65;
const NO_BLOCKHASH = '1'.repeat(32);
const BUDGET = {programId: 'ComputeBudget111111111111111111111111111111', keys: [], data: pack(['u8', 2], ['u32', 1_400_000])};

const fits = (instructions, wallet) => {
  try {
    return compileLegacy([BUDGET, ...instructions], wallet, NO_BLOCKHASH).message.length + SIGNATURE_BYTES <= PACKET_BYTES;
  } catch {
    return false;
  }
};
const once = instructions => [...new Map(instructions.map(ix => [JSON.stringify([ix.programId, ix.keys, ix.data.toString('hex')]), ix])).values()];

/**
 * `[{sites, instructions, closesNothing?}]` for the whole position in each of `sites`, the price limit of `sites[i]` in
 * `limits[i]`. The packets are sent in this order: each names the positions that are left once those before it have
 * landed; where one does not land, the rest is asked again. A close that does not fit beside the others, or that the
 * node does not take there, has its own packet.
 */
export async function closePackets(sites, node, wallet, {portfolio, limits}) {
  const built = [];
  for (const [i, site] of sites.entries()) {
    built.push({site, ix: await again(node, () => exitInstructions(site, node, wallet, 'close', {portfolio, limit: limits[i]}))});
  }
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
  const adds = ({site, ix}) => ix.some(one => one.programId === site.matcherProgram);
  // What reduces goes first: it frees margin.
  const reducing = built.filter(one => one.ix.body && !adds(one));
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
    packets.push({sites: parts.map(({site}) => site), instructions, ...(ix.closesNothing && {closesNothing: ix.closesNothing})});
    gone = closed;
  }
  return packets;
}
