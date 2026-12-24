// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The exits suite supplies the current simulator accounts on stdin and executes this plan.
import {readFileSync} from 'node:fs';
import {planKeeper} from '../../client/keeper.mjs';

const {accounts, slot, ...input} = JSON.parse(readFileSync(0, 'utf8'));
const plan = planKeeper({...input, slot: BigInt(slot), accounts: new Map(Object.entries(accounts)
  .map(([address, {owner, data}]) => [address, {owner, data: Buffer.from(data)}]))});
process.stdout.write(JSON.stringify({...plan, instructions: plan.instructions.map(ix => ({...ix, data: [...ix.data]}))}));
