// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// For the harness: what `holdings.mjs` tells and `exits.mjs` builds from the accounts it dumped, as if a node had
// answered. While something is missing the answer says what: `{need}` accounts, `{list}` of a program's accounts, or
// `{simulate}` a transaction.
// Usage: node exit-vectors.mjs <json>
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {RELEASED_DEX_SIZE} from './deployments.mjs';
import {closePackets} from './close-all.mjs';
import {transaction} from './exits.mjs';
import {holdings} from './holdings.mjs';

const input = JSON.parse(process.argv[2]);
const {site, wallet, command, args = {}, accounts, lists, simulated, clock, rent} = input;
const read = one => (one.terms ? {...one, terms: Object.fromEntries(Object.entries(one.terms)
  .map(([name, value]) => [name, name === 'priceAccount' ? value : BigInt(value)]))} : one);
if (site.terms) site.terms = read(site).terms;
const account = found => found && {owner: found.owner, data: Buffer.from(found.data, 'hex')};
const hex = built => ({program: built.programId, data: built.data.toString('hex'), keys: built.keys.map(k => [k.pubkey, k.isSigner, k.isWritable])});

class Missing extends Error {
  constructor(what) { super('missing'); this.what = what; }
}
const load = async addresses => {
  const need = addresses.filter(address => !(address in accounts));
  if (need.length) throw new Missing({need});
  return addresses.map(address => account(accounts[address]));
};
let asks = 0;
const node = {
  load,
  list: async (program, size, offset, key) => {
    if (!(program in lists)) throw new Missing({list: program});
    const found = await load(lists[program]);
    const wanted = decodeBase58(key, 32);
    return lists[program].flatMap((address, i) => (found[i]?.data.length === size && found[i].data.subarray(offset, offset + 32).equals(wanted)
      ? [{address, ...found[i]}] : []));
  },
  // `later` answers every question after the first two at another rate, as a node may.
  rent: async size => {
    const whole = BigInt(rent.base) + BigInt(rent.perByte) * BigInt(size);
    return rent.later && asks++ >= 2 ? whole / BigInt(rent.later) : whole;
  },
  clock: async () => ({slot: BigInt(clock.slot), now: BigInt(clock.now)}),
  simulate: async (instructions, payer, addresses) => {
    const asked = {instructions: instructions.map(hex), payer, addresses};
    const key = JSON.stringify(asked);
    if (!(key in simulated)) throw new Missing({simulate: asked, key});
    const {code, post} = simulated[key];
    return {code, accounts: post.map(data => data && Buffer.from(data, 'hex'))};
  },
};

for (const big of command ? ['amount', 'minOut', 'limit', 'shares', 'maxForfeit', 'maxLoss', 'maxRent'] : []) if (args[big] !== undefined) args[big] = BigInt(args[big]);

const text = value => JSON.stringify(value, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
try {
  // The simulator's programs are in no release record, so the layout of its DEX is named from its account.
  if (!site.layout) {
    const [dex] = await node.load([site.dex]);
    site.layout = dex?.data.length === RELEASED_DEX_SIZE ? 'g0003' : 'g0004';
  }
  if (command === 'close-all') {
    const sites = [site, ...args.others.map(other => ({...read(other), layout: site.layout}))];
    const {packets} = await closePackets(sites, node, wallet, {portfolio: args.portfolio, limits: args.limits.map(BigInt)});
    console.log(text({packets: packets.map(packet => ({markets: packet.closes.length, built: packet.instructions.map(hex)}))}));
  } else if (command) {
    const {instructions, funding, summary, closesNothing, accountsFirst, pricesFirst} = await transaction(site, node, wallet, command, args);
    console.log(text({built: instructions.map(hex), funding, summary, closesNothing, accountsFirst, pricesFirst}));
  } else console.log(text({holdings: await holdings(site, node, wallet)}));
} catch (error) {
  console.log(text(error instanceof Missing ? error.what : {error: error.message}));
}
