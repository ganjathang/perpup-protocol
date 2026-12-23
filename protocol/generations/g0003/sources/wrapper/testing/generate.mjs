// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Writes the test identities of the graduation suite: those of the Curve's suite with the DEX, the
// vault and the policy of the draft Wrapper, and the publisher of the FEED's draft build.
// Usage: node testing/generate.mjs <rust out file>
import { writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { render as renderCurve } from '../../curve/testing/generate.mjs';
import { renderRust as renderFeed } from '../../feed/generate.mjs';
import { policyCommitment } from '../../policy/commitment.mjs';
import { bundleCommitment, draft } from '../generate.mjs';

const bytes = (key) => `[${Array.from(key).join(', ')}]`;

export function render() {
  const keys = draft();
  let text = renderCurve().replace('sources/curve/testing/generate.mjs', 'sources/wrapper/testing/generate.mjs');
  for (const [name, key] of Object.entries({ VAULT: keys.VAULT, PRE_STATE: keys.DEX, POLICY: policyCommitment() })) {
    text = text.replace(new RegExp(`(pub const ${name}: \\[u8; 32\\] = )\\[.*\\];`), `$1${bytes(key)};`);
  }
  const publisher = renderFeed().split('\n').filter((line) => /^pub const (GENESIS_HASH|PUBLISHER_SEED):/.test(line)).join('\n');
  return `${text}${publisher}\npub const COMMITMENT: [u8; 32] = ${bytes(bundleCommitment(keys))};\n`;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [out] = process.argv.slice(2);
  if (!out) throw new Error('usage: testing/generate.mjs <rust out file>');
  writeFileSync(out, render());
}
