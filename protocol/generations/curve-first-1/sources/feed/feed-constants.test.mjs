// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {ed25519Public, encodeBase58, feedConstants, fixturePublisher, renderFeed} from './feed-constants.mjs';
import {PLACEHOLDER_KEYS, FEED_FIXTURE_PUBLISHER} from '../../../validate.mjs';

const manifest = () => JSON.parse(readFileSync(new URL('../../generation.json', import.meta.url), 'utf8'));
// A valid key that is neither the fixture nor a placeholder, derived here so no literal key sits in test sources.
const REAL = encodeBase58(ed25519Public(createHash('sha256').update('feed-constants.test release publisher').digest()));
const withPublisher = key => {
  const m = manifest();
  m.terms.feed.publishers = [key];
  delete m.terms.feed.publishersStatus;
  return m;
};

test('validate.mjs names the same fixture publisher that the draft FEED compiles', () => {
  assert.equal(FEED_FIXTURE_PUBLISHER, fixturePublisher());
  assert.ok(PLACEHOLDER_KEYS.has(fixturePublisher()));
  assert.equal(renderFeed(manifest(), 'draft').publisher, fixturePublisher());
});

test('release refuses the placeholder publisher by value', () => {
  assert.throws(() => feedConstants(withPublisher('DevnetFeedPub1isherP1aceho1der11111111111111'), 'release'), /is a placeholder/);
});

test('release refuses the draft fixture publisher by value', () => {
  assert.throws(() => feedConstants(withPublisher(fixturePublisher()), 'release'), /is the draft fixture publisher/);
});

test('release refuses a placeholder status annotation even with a real key', () => {
  const m = withPublisher(REAL);
  m.terms.feed.publishersStatus = 'PLACEHOLDER: not chosen';
  assert.throws(() => feedConstants(m, 'release'), /is a placeholder/);
});

test('release accepts a real publisher key', () => {
  assert.equal(renderFeed(withPublisher(REAL), 'release').publisher, REAL);
});

test('the evidence confidence bound may not exceed the adapter or matcher bound', () => {
  const m = manifest();
  m.terms.launch.evidence.maxConfBps = m.terms.launch.adapter.maxConfBps + 1;
  assert.throws(() => feedConstants(m, 'draft'), /must not exceed \$\.terms\.launch\.adapter\.maxConfBps/);
  const n = manifest();
  n.terms.launch.matcher.maxConfBps = n.terms.launch.evidence.maxConfBps - 1;
  assert.throws(() => feedConstants(n, 'draft'), /must not exceed \$\.terms\.launch\.matcher\.maxConfBps/);
});

test('two venues on one DEX program are refused', () => {
  const m = manifest();
  m.terms.feed.venues[1].dexProgram = m.terms.feed.venues[0].dexProgram;
  assert.throws(() => feedConstants(m, 'draft'), /listed twice/);
});
