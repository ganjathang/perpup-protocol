// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {run} from './exit-cli.mjs';

const key = '11111111111111111111111111111111';
const site = Object.fromEntries(['register', 'curve', 'wrapper', 'core', 'adapterProgram', 'matcherProgram', 'dex', 'vault', 'quoteMint',
  'tokenProgram', 'mint'].map(name => [name, key]));

test('close-all takes a further market and one price limit for each', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'close-all-'));
  try {
    const config = join(dir, 'site.json');
    writeFileSync(config, JSON.stringify({...site, epoch: 0, layout: 'g0004', terms: {target: '2000000', curveFee: 80, tradingFee: 10,
      leverage: 3, priceAccount: key, kind: 0}}));
    const asked = more => run(['close-all', '--rpc', 'http://localhost:1', '--config', config, '--wallet', key, '--portfolio', key, ...more],
      {connectionOf: () => ({}), print: () => {}, note: () => {}});
    for (const more of [['--limits', '1'], ['--also', config, '--limits', '1'], ['--also', config, '--limits', '1,0']]) {
      await assert.rejects(asked(more), /--limits with one price for each/);
    }
    await assert.rejects(asked(['--also', config, '--limit', '1']), /close-all does not take --limit/);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
});
