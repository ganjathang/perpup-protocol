// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Faulty Wrappers for the harness: each differs from the production source in the lines named here.
// Most show that the Curve and the Verifier refuse a graduation whatever the Wrapper did. The two
// before the last lack one check of the LP lifecycle and show what a holder would lose without it. The last
// pays a hundredth less and locks it instead; its accounts agree with each other, so only a second
// calculation finds it.
// Usage: node faults.mjs                      prints the names
//        node faults.mjs <name> <module dir>  patches a staged copy of the Wrapper's modules
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const unchecked = ['Graduate', '  checkDeposited ctx arr\n', ''];
export const FAULTS = {
  price: [['Graduate', 'callCreateMarket ctx arr (← loadU64 values 0)', 'callCreateMarket ctx arr ((← loadU64 values 0) + 1)']],
  ceiling: [['Graduate', '(← loadU64 cap Policy.Cap.maxOi)\n', '((← loadU64 cap Policy.Cap.maxOi) - 1)\n']],
  inventory: [['Graduate', 'callInitMatcher ctx arr (← loadU64 cap Policy.Cap.inventory)', 'callInitMatcher ctx arr ((← loadU64 cap Policy.Cap.inventory) + 1)']],
  reward: [['Create', 'pubkeyCopy (ctx + Ctx.reward) (s + 144)', 'pubkeyCopy (ctx + Ctx.reward) (← keyAt (← loadU64 ctx Ctx.list) 0)']],
  margin: [['Calls', 'storeU64 d 9 Policy.MARKET_IM_BPS', 'storeU64 d 9 (Policy.MARKET_IM_BPS + 1)']],
  unbound: [['Graduate', '  callBindMatcher ctx arr\n', ''], unchecked],
  noticed: [['Graduate', '  callBindMatcher ctx arr\n', '']],
  receiver: [['Graduate', '  closeReceiver ctx arr\n', '']],
  record: [['Graduate', 'storeU64 p Pool.migrationPrice (← loadU64 values 0)', 'storeU64 p Pool.migrationPrice ((← loadU64 values 0) + 1)']],
  empty: [['Graduate', '  openMarket ctx arr values\n', ''], unchecked, ['Graduate', '  closeReceiver ctx arr\n', '']],
  reservation: [['LpCollect', '  SolanaM.require ((← loadU64 d Lot.lock) != 0) errLot\n', '']],
  reference: [['LpExecute', '  return referenceQualifies', '  return false && referenceQualifies']],
  split: [['LpExecute', '  let pay := shareOf paid equity total\n', '  let paid := if paid < shares then paid - paid / 100 else paid\n  let pay := shareOf paid equity total\n']],
};

export function patch(name, read) {
  const changed = {};
  for (const [module, from, to] of FAULTS[name]) {
    const text = changed[module] ?? read(module);
    if (text.split(from).length !== 2) throw new Error(`fault ${name}: the line occurs ${text.split(from).length - 1} times in ${module}`);
    changed[module] = text.replace(from, () => to);
  }
  return changed;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [name, folder] = process.argv.slice(2);
  if (name === undefined) console.log(Object.keys(FAULTS).join('\n'));
  else for (const [module, text] of Object.entries(patch(name, (m) => readFileSync(join(folder, `${m}.lean`), 'utf8')))) writeFileSync(join(folder, `${module}.lean`), text);
}
