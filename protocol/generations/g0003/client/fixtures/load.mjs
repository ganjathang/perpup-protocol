// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Reads the recorded transactions of the Rust harness for the tests. Each file names the harness
// commit, the hashes of the programs that executed them, and the generator that wrote it.
import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';

const read = name => JSON.parse(readFileSync(new URL(`${name}.json`, import.meta.url), 'utf8'));

const account = recorded => recorded && {
  owner: recorded.owner, lamports: BigInt(recorded.lamports), executable: recorded.executable, length: recorded.length,
  data: recorded.data === undefined ? null : Buffer.from(recorded.data, 'hex'), executableSha256: recorded.executableSha256,
};
const snapshot = recorded => recorded && new Map(Object.entries(recorded).map(([key, value]) => [key, account(value)]));

const instruction = ({program, accounts, data}) => ({
  programId: program, keys: accounts.map(([pubkey, isSigner, isWritable]) => ({pubkey, isSigner, isWritable})), data: Buffer.from(data, 'hex'),
});

/** `{identities, vectors, find(name)}` of a suite: register, curve, feed, graduation, lp, risk or liquidation. */
export function loadSuite(name) {
  const {identities, vectors, source} = read(name);
  // A refused attempt holds only what differs from the vector it is based on.
  const whole = v => {
    const base = v.basedOn && vectors.find(({name: wanted}) => wanted === v.basedOn);
    return base ? {...v, instructions: v.instructions ?? base.instructions, before: {...base.before, ...v.before}} : v;
  };
  const parsed = vectors.map(whole).map(v => ({...v, instructions: v.instructions.map(instruction), before: snapshot(v.before), after: snapshot(v.after)}));
  return {source, identities, vectors: parsed, find: wanted => {
    const found = parsed.find(v => v.name === wanted);
    if (!found) throw new Error(`no vector ${wanted}`);
    return found;
  }};
}

export const solanaErrors = () => read('solana-errors');
export const errorCodes = () => read('error-codes');
export const manifestVector = () => read('manifest-vector');

/** `Policy.lean` of the recorded programs. */
export const policySource = () => read('policy').text;

/** The recorded executables of the first FEED and of the one compiled to follow it. */
export const feedExecutables = () => Object.fromEntries(Object.entries(read('feed-executables').programs).map(([name, packed]) => [name, gunzipSync(Buffer.from(packed, 'base64'))]));

/** The build input of the harness that no account holds: the mint its Curve refused as the source quote mint. */
export const sourceQuoteMint = () => read('curve').vectors.find(({name}) => name === 'Open: the source quote mint').inputs.mint;
/** The harness builds its Verifier for a collateral whose issuer can freeze. */
export const COLLATERAL = {dexAllowFreeze: 1};

/** The manifest of the graduation suite's release, from its identities and the record the Register wrote. */
export function manifestParts(identities, record) {
  return {
    platform: {register: identities.register, curve: identities.curve, quoteMint: identities.quoteMint, sourceQuoteMint: sourceQuoteMint(), tokenProgram: identities.tokenProgram},
    release: {
      sequence: String(record.sequence), predecessor: record.predecessor, handoverIface: record.handoverIface, verifierIface: record.verifierIface,
      evidenceTimeOffset: record.evidenceTimeOffset, evidenceSlotOffset: record.evidenceSlotOffset, evidenceMinSize: record.evidenceMinSize,
      schemaId: String(record.schemaId), wrapper: identities.wrapper, verifier: identities.verifier, feedProgram: identities.feed,
      components: [identities.core, identities.adapter, identities.matcher], vault: identities.vault, preState: identities.dex,
      policy: record.policy.toString('hex'), qualification: record.qualification.toString('hex'),
    },
    executables: identities.executables,
    collateral: COLLATERAL,
    feed: {predecessorFeed: null},
  };
}

/** Release record of the LP suite as far as a pool context reads it; its vectors do not hold the account. */
export const releaseOf = ids => ({wrapper: ids.wrapper, verifier: ids.verifier, feedProgram: ids.feed, component0: ids.core, component1: ids.adapter, component2: ids.matcher,
  quoteMint: ids.quoteMint, tokenProgram: ids.tokenProgram, vault: ids.vault, preState: ids.dex});
