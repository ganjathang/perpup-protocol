// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The release manifest: the platform programs, one bundle, and the digest under which the Register
// records that bundle (section 5.1). Every address the client uses comes from here.
import {createHash} from 'node:crypto';
import {INSTRUCTIONS_SYSVAR, SYSTEM_PROGRAM, configAddress, releaseAddress} from './addresses.mjs';
import {ZERO_KEY, isKey, pack} from './bytes.mjs';

export const PROGRAM_DATA_HEADER = 45;
const sha256 = (...parts) => parts.reduce((hash, part) => hash.update(part), createHash('sha256')).digest();

/** Digest of a program's executable range: all of ProgramData after its header, padding included. */
export const executableDigest = programData => sha256(programData.subarray(PROGRAM_DATA_HEADER)).toString('hex');

const isHash = value => typeof value === 'string' && /^[0-9a-f]{64}$/.test(value);
const isUint = bits => value => Number.isInteger(value) && value >= 0 && value < 2 ** bits;
const isU64Text = value => typeof value === 'string' && /^(0|[1-9]\d{0,19})$/.test(value) && BigInt(value) < 2n ** 64n;
/** The components of this Generation: Core, Adapter and Matcher, in this order. */
const COMPONENTS = 3;
const areComponents = check => value => Array.isArray(value) && value.length === COMPONENTS && value.every(check);
const areDifferent = values => new Set(values).size === values.length;

const SHAPE = {
  platform: {register: isKey, curve: isKey, quoteMint: isKey, sourceQuoteMint: isKey, tokenProgram: isKey},
  release: {
    sequence: isU64Text, predecessor: isKey, handoverIface: isUint(16), verifierIface: isUint(16), evidenceTimeOffset: isUint(16), evidenceSlotOffset: isUint(16),
    evidenceMinSize: isUint(32), schemaId: isU64Text, wrapper: isKey, verifier: isKey, feedProgram: isKey, components: value => areComponents(isKey)(value) && areDifferent(value), vault: isKey, preState: isKey,
    policy: isHash, qualification: isHash,
  },
  executables: {register: isHash, curve: isHash, wrapper: isHash, verifier: isHash, feedProgram: isHash, components: areComponents(isHash)},
  collateral: {dexAllowFreeze: value => value === 0 || value === 1},
  // `PREDECESSOR_FEED` of the FEED build behind `executables.feedProgram`, null for one without (section 8.3).
  feed: {predecessorFeed: value => value === null || (isKey(value) && value !== ZERO_KEY)},
};

function checkObject(value, shape, path) {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) throw new Error(`manifest: ${path} is missing`);
  const names = new Set([...Object.keys(shape), ...Object.keys(value)]);
  for (const name of names) {
    if (!Object.hasOwn(shape, name)) throw new Error(`manifest: unknown field ${path}.${name}`);
    if (!Object.hasOwn(value, name) || !shape[name](value[name])) throw new Error(`manifest: ${path}.${name} is missing or malformed`);
  }
}

/** The 32 bytes of `ReleaseV1.manifest` for this bundle. */
export function manifestDigest({platform, release, executables}) {
  const components = release.components.map(key => ['key', key]);
  return sha256('PUMANI01', pack(
    ['u64', BigInt(release.sequence)], ['u16', release.handoverIface], ['u16', release.verifierIface], ['u16', release.evidenceTimeOffset],
    ['u16', release.evidenceSlotOffset], ['u32', release.evidenceMinSize], ['u8', release.components.length], ['key', release.predecessor],
    ['key', release.wrapper], ['key', release.verifier], ['key', release.feedProgram], ['key', platform.quoteMint], ['key', platform.tokenProgram],
    ['key', release.vault], ['key', release.preState], ...components, ['bytes:32', Buffer.from(release.policy, 'hex')],
    ['bytes:32', Buffer.from(release.qualification, 'hex')], ['u64', BigInt(release.schemaId)],
    ...[executables.wrapper, executables.verifier, executables.feedProgram, ...executables.components].map(hash => ['bytes:32', Buffer.from(hash, 'hex')]),
  )).toString('hex');
}

/** The thirteen accounts every graduation under this release shares, section 10.3 of the contract. */
export const sharedAccounts = ({platform, release}) => [
  SYSTEM_PROGRAM, platform.tokenProgram, ...release.components, platform.quoteMint, release.preState, release.vault, configAddress(platform.register),
  releaseAddress(platform.register, BigInt(release.sequence)), INSTRUCTIONS_SYSVAR, release.verifier, platform.register];

/** The table and its whole content in stored order: one address more would make another transaction. */
function checkLookupTable(table, parts) {
  if (table === null) return;
  checkObject(table, {address: isKey, addresses: value => Array.isArray(value) && value.every(isKey)}, 'lookupTable');
  const wanted = sharedAccounts(parts);
  if (table.addresses.length !== wanted.length || !wanted.every(address => table.addresses.includes(address))) {
    throw new Error('manifest: lookupTable has to list exactly the thirteen shared accounts of a graduation');
  }
}

/** Freezes a value made of objects, lists and primitives. */
export function deepFreeze(value) {
  if (value !== null && typeof value === 'object') Object.values(value).forEach(deepFreeze);
  return Object.freeze(value);
}

/** Checks a parsed manifest file and returns an unchangeable copy. Its digest has to follow from its own content. */
export function parseManifest(file) {
  const value = structuredClone(file);
  const {version, clusterGenesisHash, digest, lookupTable, ...parts} = value ?? {};
  if (version !== 1) throw new Error('manifest: unknown version');
  if (!isKey(clusterGenesisHash)) throw new Error('manifest: clusterGenesisHash is missing or malformed');
  checkObject(parts, Object.fromEntries(Object.keys(SHAPE).map(name => [name, value => value !== undefined])), 'manifest');
  for (const [name, shape] of Object.entries(SHAPE)) checkObject(parts[name], shape, name);
  if (parts.feed.predecessorFeed === parts.release.feedProgram) throw new Error('manifest: the FEED cannot be its own predecessor');
  if (digest !== manifestDigest(parts)) throw new Error('manifest: the digest does not belong to this bundle');
  if (!areDifferent(sharedAccounts(parts))) throw new Error('manifest: the shared accounts of a graduation have to be thirteen different ones');
  checkLookupTable(lookupTable, parts);
  return deepFreeze(value);
}

/** Names of the programs whose codes the error table does not hold; their codes are small numbers. */
export const programNames = ({platform, release}) => ({
  [SYSTEM_PROGRAM]: 'System', [platform.tokenProgram]: 'Token', [release.components[0]]: 'Core', [release.components[1]]: 'Adapter', [release.components[2]]: 'Matcher'});

/** Fields in which a release record differs from the manifest; empty when it is this bundle. */
export function releaseDifferences(record, {platform, release, digest}) {
  const components = [0, 1, 2, 3].map(i => release.components[i] ?? ZERO_KEY);
  const expected = {
    sequence: BigInt(release.sequence), handoverIface: release.handoverIface, verifierIface: release.verifierIface, evidenceTimeOffset: release.evidenceTimeOffset,
    evidenceSlotOffset: release.evidenceSlotOffset, evidenceMinSize: release.evidenceMinSize, componentCount: release.components.length,
    predecessor: release.predecessor, wrapper: release.wrapper, verifier: release.verifier, feedProgram: release.feedProgram, quoteMint: platform.quoteMint,
    tokenProgram: platform.tokenProgram, vault: release.vault, preState: release.preState, component0: components[0], component1: components[1],
    component2: components[2], component3: components[3], policy: release.policy, qualification: release.qualification, schemaId: BigInt(release.schemaId), manifest: digest,
  };
  return Object.keys(expected).filter(name => (Buffer.isBuffer(record[name]) ? record[name].toString('hex') : record[name]) !== expected[name]);
}
