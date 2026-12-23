// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import test from 'node:test';
import {renderLimits} from './fixtures/generator/limits.mjs';

test('the limits are those of the recorded policy', () => {
  const policy = JSON.parse(readFileSync(new URL('fixtures/policy.json', import.meta.url)));
  assert.equal(readFileSync(new URL('limits.mjs', import.meta.url), 'utf8'), renderLimits(policy));
  assert.throws(() => renderLimits({...policy, text: ''}), /no limit/);
});
