// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//
// Programs for the harness that differ from the built ones: each changes one place of a staged copy.
// Usage: node faults.mjs                 lists the faults
//        node faults.mjs <fault> <dir>   applies one in <dir> and lists its program and the modules to compile again, in order
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const risk = 'storeU64 values Val.risk risk';
const base = 'storeU64 values Val.base base';
const maxOi = 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES))';
const capital = 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 (← loadU64 c Crv.capitalPaid)';
const buffer = 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 (← loadU64 c Crv.bufferPaid)';

const handedOut = 'handOut arr args (← acc arr 4) (← acc arr 7) errReserveMoved';

/** Modules in the order they are compiled; a changed one and all after it are compiled again. For the Wrapper these are the
    modules of the pool's shares: none of them imports `Graduate` or `Reserve`, so a fault there compiles it and `Program`
    alone. */
const MODULES = { Curve: ['Handover', 'Finalize', 'Program'], Wrapper: ['LpLayout', 'LpMath', 'LpRules', 'LpSupport', 'LpRecords', 'LpCalls', 'LpMarket', 'LpFees',
  'LpRequest', 'LpExecute', 'LpSettle', 'LpCollect', 'LpAssert', 'LpDispatch', 'Program'] };

export const FAULTS = {
  risk_high: [risk, 'storeU64 values Val.risk (risk + 1)'],
  risk_low: [risk, 'storeU64 values Val.risk (risk - 1)'],
  base_high: [base, 'storeU64 values Val.base (base + 1)'],
  base_low: [base, 'storeU64 values Val.base (base - 1)'],
  max_high: [maxOi, 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES) + 1)'],
  max_low: [maxOi, 'storeU64 values Val.maxOi (min Policy.OI_QUANTITY_MAX (base * Matcher.Policy.MAX_OI_CAPACITIES) - 1)'],
  capital: [capital, 'callDeposit ctx (← acc arr 15) (← acc arr 8) 6 ((← loadU64 c Crv.capitalPaid) - 1)'],
  buffer: [buffer, 'callDeposit ctx (← acc arr 12) (← acc arr 19) 24 ((← loadU64 c Crv.bufferPaid) - 1)'],
  ceiling: ['SolanaM.require (reserved <= ceiling) errCeiling', 'SolanaM.require (reserved <= ceiling * 2) errCeiling'],
  // The first capacity comes from the curve's reserve instead of the capital that was paid.
  base_reserve: ['let money ← loadU64 c Crv.capitalPaid', 'let money ← loadU64 c Crv.reserve'],
  // The reservation asks Core for another trading fee than the curve's.
  trading_fee: ['storeU64 d 25 fee', 'storeU64 d 25 (fee - 1)', 'Reserve'],
  // A Curve for the cases with more capital than the reserve: its record names the pot on top, and the fee escrow pays the
  // part of the pool.
  extra_capital: [handedOut, `${handedOut}
  storeU64 c Crv.capitalPaid ((← loadU64 c Crv.reserve) + (← loadU64 c Crv.pot))
  storeU64 args 8 (← loadU64 c Crv.poolPart)
  transferByCurve (← acc arr 10) (← acc arr 5) (← acc arr 7) (← acc arr 0) args`, 'Handover', 'Curve'],
  // The pool's shares: a deposit that does not pay for the buffer, a buffer paid out before the
  // resolution, a deposit priced without Core's refresh, a cost rounded in the joiner's favour.
  lp_buffer: ['loadU64 (AccountView.dataPtr market) Mkt.buffer', 'pure 0', 'LpMarket'],
  lp_early_buffer: ['if status == 2 then buffer else 0', 'if status <= 2 then buffer else 0', 'LpFees'],
  lp_no_refresh: ['  refreshPool block 0\n  settleFees', '  settleFees', 'LpExecute'],
  lp_rounding: ['quotientUp minted base total', 'quotient minted base total', 'LpMath'],
};

export const fileOf = fault => FAULTS[fault][2] ?? 'Graduate';
export const programOf = fault => FAULTS[fault][3] ?? 'Wrapper';

export function apply(source, fault) {
  if (!FAULTS[fault]) throw new Error(`unknown fault ${fault}`);
  const [from, to] = FAULTS[fault];
  if (source.split(from).length !== 2) throw new Error(`${fault}: the line to change is not there exactly once`);
  return source.replace(from, to);
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  const [fault, directory] = process.argv.slice(2);
  if (!fault) process.stdout.write(`${Object.keys(FAULTS).join('\n')}\n`);
  else {
    const [program, module] = [programOf(fault), fileOf(fault)];
    const file = join(directory, program, `${module}.lean`);
    writeFileSync(file, apply(readFileSync(file, 'utf8'), fault));
    const all = MODULES[program];
    const again = all.includes(module) ? all.slice(all.indexOf(module)) : [module, 'Program'];
    process.stdout.write(`${[program, ...again].join(' ')}\n`);
  }
}
