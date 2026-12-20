// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {createHash, createPrivateKey, createPublicKey} from 'node:crypto';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {decodeBase58} from '../../../../../client/lib/solana.mjs';
import {checkReleaseInput, isKey32} from '../../../../../tools/spec/check-spec.mjs';
import {placeholder} from '../../../../../tools/spec/release-elf.mjs';

export const terms = JSON.parse(readFileSync(new URL('../../spec/terms.json', import.meta.url), 'utf8'));
export const FIXTURE_PUBLISHER_LABEL = 'perpup g0002 test fixture: publisher';
export const FIXTURE_LAUNCH_LABEL = 'perpup g0002 test fixture: launch';

function fixtureKey(label) {
  const seed = createHash('sha256').update(label).digest();
  const pkcs8 = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]);
  return createPublicKey(createPrivateKey({key: pkcs8, format: 'der', type: 'pkcs8'}))
    .export({format: 'der', type: 'spki'}).subarray(-32);
}

const identity = name => terms.identities.find(item => item.id === name)?.value;
const GENESIS = identity('GENESIS_HASH');
const fixedKey = name => decodeBase58(identity(name), 32);
const keyWords = bytes => [0, 8, 16, 24].map(offset => bytes.readBigUInt64LE(offset));
const rustBytes = bytes => `[${Array.from(bytes).join(', ')}]`;

export function renderFeedConfig(profile, input) {
  const pubFixture = fixtureKey(FIXTURE_PUBLISHER_LABEL);
  const launchFixture = fixtureKey(FIXTURE_LAUNCH_LABEL);
  let publisher;
  let launchProgram;
  if (profile === 'draft') {
    if (input !== undefined) throw new Error('draft takes its public fixture keys only');
    publisher = pubFixture;
    launchProgram = launchFixture;
  } else if (profile === 'release') {
    if (!input || typeof input !== 'object') throw new Error('release build input required');
    if (input.profile !== 'release' || input.feedProfile !== 'release')
      throw new Error('explicit release profiles required for Launch and FEED');
    const pubKey = input.publisher;
    if (!isKey32(pubKey)) throw new Error('release publisher must be a non-placeholder 32-byte public key');
    publisher = decodeBase58(pubKey, 32);
    if (publisher.equals(pubFixture)) throw new Error('the draft fixture publisher cannot be used for release');
    if (placeholder(pubKey)) throw new Error('release publisher must be a non-placeholder 32-byte public key');
    const launchKey = input.identities?.LAUNCH_PROGRAM;
    if (!isKey32(launchKey)) throw new Error('release LAUNCH_PROGRAM must be a non-placeholder 32-byte public key');
    launchProgram = decodeBase58(launchKey, 32);
    if (launchProgram.equals(launchFixture)) throw new Error('the draft fixture LAUNCH_PROGRAM cannot be used for release');
    if (placeholder(launchKey)) throw new Error('release LAUNCH_PROGRAM must be a non-placeholder 32-byte public key');
    const errors = checkReleaseInput(terms, input);
    if (errors.length) throw new Error(errors.join('\n'));
  } else {
    throw new Error('expected draft or release FEED profile');
  }

  const keys = {
    PUBLISHER_0: publisher,
    LAUNCH_PROGRAM: launchProgram,
    GENESIS_HASH: decodeBase58(GENESIS, 32),
    FEED_QUOTE_MINT: fixedKey('FEED_QUOTE_MINT'),
    WSOL_MINT: fixedKey('WSOL_MINT'),
    INSTRUCTIONS_SYSVAR: fixedKey('INSTRUCTIONS_SYSVAR'),
    ED25519_PROGRAM: fixedKey('ED25519_PROGRAM'),
  };
  const leanTypes = {i8: 'UInt8', u8: 'UInt8', u64: 'UInt64'};
  const constants = terms.constants.filter(item => item.programs.includes('feed'));
  const venues = terms.venues.map(item => item.id);
  const publisherCount = constants.find(item => item.id === 'PUBLISHER_COUNT')?.value;
  const publisherThreshold = constants.find(item => item.id === 'PUBLISHER_THRESHOLD')?.value;
  if (publisherCount !== '1' || publisherThreshold !== '1') {
    throw new Error('this FEED implements exactly one publisher at threshold one');
  }

  const lean = [
    '-- Generated from g0002/spec/terms.json and the selected FEED build profile.',
    'import LeanSVM',
    'namespace PerpUpG0002.FeedConfig',
    ...Object.entries(keys).flatMap(([name, bytes]) =>
      keyWords(bytes).map((word, i) => `abbrev ${name}_W${i} : UInt64 := 0x${word.toString(16)}`)),
    ...constants.map(({id, value, type}) => {
      if (!leanTypes[type]) throw new Error(`unhandled FEED term type ${type}: ${id}`);
      const number = BigInt(value);
      return `abbrev ${id} : ${leanTypes[type]} := ${type === 'i8' ? BigInt.asUintN(8, number) : number}`;
    }),
    `@[inline] def venueRegistered (venue : UInt16) : Bool := ${venues.map(id => `venue == ${id}`).join(' || ')}`,
    'end PerpUpG0002.FeedConfig',
    '',
  ].join('\n');
  const rust = [
    '// Generated from the same FEED v2 build input as FeedConfig.lean.',
    `const FEED_PUBLISHER: [u8; 32] = ${rustBytes(publisher)};`,
    `const FEED_LAUNCH_PROGRAM: [u8; 32] = ${rustBytes(launchProgram)};`,
    `const FEED_GENESIS: [u8; 32] = ${rustBytes(keys.GENESIS_HASH)};`,
    `const FEED_QUOTE_MINT: [u8; 32] = ${rustBytes(keys.FEED_QUOTE_MINT)};`,
    `const FEED_WSOL_MINT: [u8; 32] = ${rustBytes(keys.WSOL_MINT)};`,
    `const FEED_VENUES: [u16; ${venues.length}] = [${venues.join(', ')}];`,
    '',
  ].join('\n');
  return {lean, rust};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [profile, out, inputFile] = process.argv.slice(2);
  if (!out || process.argv.length > 5) throw new Error('usage: feed-constants.mjs draft|release output [release-input.json]');
  const input = inputFile === undefined ? undefined : JSON.parse(readFileSync(inputFile, 'utf8'));
  const {lean, rust} = renderFeedConfig(profile, input);
  mkdirSync(join(out, 'PerpUpG0002'), {recursive: true});
  writeFileSync(join(out, 'PerpUpG0002/FeedConfig.lean'), lean);
  writeFileSync(join(out, 'perpup_feed_terms.rs'), rust);
}
