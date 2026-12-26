// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// For the harness: what `holdings.mjs` tells and builds from the accounts it dumped, as if a node had answered. While an
// account is missing the answer is `{need}`, the addresses to dump as well.
// Usage: node exit-vectors.mjs <json>
import {decodeBase58} from '../../../../client/lib/solana.mjs';
import {exitInstructions} from './exits.mjs';
import {holdings} from './holdings.mjs';

const input = JSON.parse(process.argv[2]);
const {site, wallet, command, args = {}, accounts, listed, clock, rent} = input;
const account = found => found && {owner: found.owner, data: Buffer.from(found.data, 'hex')};

class Missing extends Error {
  constructor(need) { super('missing accounts'); this.need = need; }
}
const load = async addresses => {
  const need = addresses.filter(address => !(address in accounts));
  if (need.length) throw new Missing(need);
  return addresses.map(address => account(accounts[address]));
};
const node = {
  load,
  list: async (program, size, offset, key) => {
    const found = await load(listed);
    const wanted = decodeBase58(key, 32);
    return listed.filter((_, i) => found[i]?.owner === program && found[i].data.length === size && found[i].data.subarray(offset, offset + 32).equals(wanted));
  },
  rent: async size => BigInt(rent.base) + BigInt(rent.perByte) * BigInt(size),
  clock: async () => ({slot: BigInt(clock.slot), now: BigInt(clock.now)}),
};

const hex = built => ({program: built.programId, data: built.data.toString('hex'), keys: built.keys.map(k => [k.pubkey, k.isSigner, k.isWritable])});
for (const big of ['amount', 'minOut', 'limit', 'shares', 'maxForfeit']) if (args[big] !== undefined) args[big] = BigInt(args[big]);

try {
  const answer = command ? {built: (await exitInstructions(site, node, wallet, command, args)).map(hex)}
    : {holdings: await holdings(site, node, wallet, args)};
  console.log(JSON.stringify(answer, (_, value) => (typeof value === 'bigint' ? value.toString() : value)));
} catch (error) {
  if (!(error instanceof Missing)) throw error;
  console.log(JSON.stringify({need: error.need}));
}
