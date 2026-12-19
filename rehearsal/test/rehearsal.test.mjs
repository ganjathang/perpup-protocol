// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {draftBuild, draftManifestText} from '../draft-manifest.mjs';
import {agaveVersionProblem} from '../validator.mjs';

test('the draft build command takes the manifest path as given, relative or absolute', () => {
  const b = draftBuild('draft.json', '/work/repo');
  assert.equal(b.absolute, '/work/repo/draft.json', 'the file is written against the working directory');
  assert.equal(b.env.CURVE_FIRST_GENERATION_JSON, 'draft.json');
  assert.equal(b.command, "CURVE_FIRST_GENERATION_JSON='draft.json' protocol/generations/curve-first-1/build.sh --profile draft");
  assert.equal(draftBuild('/abs/x.json', '/elsewhere').absolute, '/abs/x.json');
  assert.equal(draftBuild('/abs/x.json', '/elsewhere').command, "CURVE_FIRST_GENERATION_JSON='/abs/x.json' protocol/generations/curve-first-1/build.sh --profile draft");
  assert.match(draftBuild("it's.json", '/w').command, /'it'\\''s\.json'/);
});

test('the draft manifest is a draft with placeholder program ids', () => {
  const m = JSON.parse(draftManifestText());
  assert.equal(m.status, 'draft');
  assert.match(m.programs.launch.id, /^PLACEHOLDER:/);
});

test('only an Agave 4.3 validator is accepted, with a message naming PERPUP_SOLANA_BIN', () => {
  assert.equal(agaveVersionProblem('solana-test-validator 4.3.0 (src:abcd; feat:1, client:Agave)'), null);
  assert.equal(agaveVersionProblem('solana-test-validator 4.3.2 (client:Agave)'), null);
  assert.match(agaveVersionProblem('solana-test-validator 2.1.0 (client:Agave)'), /PERPUP_SOLANA_BIN/);
  assert.match(agaveVersionProblem(''), /not found|PERPUP_SOLANA_BIN/);
});
