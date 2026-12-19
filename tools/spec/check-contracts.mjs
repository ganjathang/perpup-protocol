// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Independent contract for the fields supplied by each transfer invocation.
// The other wire fields are literals or expressions supplied by the CPI contract itself.
const amountRole = {
  'token.transferChecked': a => `${a.source} → ${a.destination}`,
  'token.mintTo': a => a.destination,
  'token.burn': a => a.account,
  'core.depositBuffer': a => a.sourceToken,
  'core.claimReward': a => a.destination,
  'core.depositCollateral': a => a.source,
  'core.withdrawCollateral': (a, form) => `${a.destination}/${form}`,
};

const feeSettlement = [
  ['core.claimReward', 'feeEscrow', 'accrued'],
  ['core.depositCollateral', 'feeEscrow', 'lpPart'],
];
const withdrawals = destination => [7, 8].map(form => ['core.withdrawCollateral', `${destination}/${form}`, 'pay']);

const transferAmounts = {
  'launch.buy': [
    ['token.transferChecked', 'buyerQuote → escrow', 'spend'],
    ['token.transferChecked', 'buyerQuote → feeEscrow', 'fee'],
    ['token.mintTo', 'buyerShares', 'shares'],
  ],
  'launch.sell': [
    ['token.burn', 'sellerShares', 'shares'],
    ['token.transferChecked', 'escrow → sellerQuote', 'net'],
    ['token.transferChecked', 'escrow → feeEscrow', 'fee'],
  ],
  'launch.graduate': [
    ['core.depositBuffer', 'feeEscrow', 'bufferSeed'],
    ['core.depositCollateral', 'escrow', 'funds'],
  ],
  'launch.settleFees': feeSettlement,
  'launch.sweep': [['token.transferChecked', 'feeEscrow → treasury', 'amount']],
  'launch.resetEmptyCurve': [
    ['token.transferChecked', 'escrow → treasury', 'the escrow balance'],
    ['token.transferChecked', 'feeEscrow → treasury', 'the feeEscrow balance'],
  ],
  'launch.deposit': [
    ...feeSettlement,
    ['core.depositCollateral', 'depositorQuote', 'cost'],
    ['token.mintTo', 'depositorShares', 'minted'],
  ],
  'launch.redeem': [...feeSettlement, ['token.burn', 'holderShares', 'shares'], ...withdrawals('holderQuote')],
  'launch.settleLocked': [...feeSettlement, ...withdrawals('releaseEscrow')],
  'launch.collectLocked': [['token.transferChecked', 'releaseEscrow → holderQuote', 'due']],
  'launch.recoverOrphan': [...feeSettlement, ...withdrawals('treasury')],
};

const same = (actual, expected) => JSON.stringify(actual) === JSON.stringify(expected);

export function checkTransferAmounts(instructions, contracts, errors) {
  for (const id of Object.keys(amountRole)) {
    const fields = contracts.find(c => c.id === id)?.data.filter(d => d.binding !== undefined) ?? [];
    const amount = fields[0];
    if (fields.length !== 1 || amount.binding !== 'amount' || amount.type !== 'u64' || amount.offset !== 1 || amount.size !== 8 || !/^amount(?: \(|$)/.test(amount.value)) {
      errors.push(`cpi.${id}: amount must be the bound u64 field at byte 1`);
    }
  }
  for (const ix of instructions) {
    const actual = ix.checks.flatMap(c => (c.cpi ?? []).filter(x => Object.hasOwn(amountRole, x.contract))
      .map(x => [x.contract, amountRole[x.contract](x.accounts ?? {}, x.form), x.bind?.amount]));
    const expected = transferAmounts[ix.id] ?? [];
    if (!same(actual, expected)) {
      errors.push(`${ix.id}: CPI amount sources differ from the transfer contract (expected ${expected.map(([id, role, amount]) => `${id} ${role} = ${amount}`).join(', ') || 'none'})`);
    }
  }
}

// Lock rules that must match complete rows rather than fragments. Their numbered positions and
// the full check order fix which checks run before creation, withdrawal and collection.
const lockInstructions = {
  graduate: {
    accounts: [
      [17,"releaseEscrow","pda",true,false,false],
    ],
    effects: [
      "phase = 2 (Graduated); frozenAt = 0; graduatedAt = Clock.unix_timestamp; reserve = 0; lotExp = marketFeed.lotExp; rewardBump; market, portfolio, matcherCtx, releaseEscrow, marketFeed (keys); lockedShares = 0, lockEpoch = 0; marketId; migrationPrice = price; migrationDepth = depth; bufferSeed. virtualQuote and virtualShares keep their last values.",
    ],
  },
  redeem: {
    order: ["InvalidInstructionData",901,"MissingRequiredSignature",901,900,901,901,901,901,902,"callee","callee",904,"callee",901,922,905,906,927,902,911,912,903,900,901,930,"ArithmeticOverflow","create","callee",904],
    rules: [
      [20, "shares > 0 and shares <= A, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q."],
      [21, "pay > 0 or flags bit 0 is set, where, in exact arithmetic (the products exceed 64 bits; SPEC 10.4): num = 0 when reserve x T <= L x E, else reserve x T - L x E; den = A x E; lock = 0 when num = 0, lock = shares when num >= den, else ceil(shares x num / den); pay = floor((shares - lock) x E / T)."],
      [22, "forfeit = 0 or flags bit 1 is set, where forfeit = floor((shares - lock) x residual / T): the pool shares that leave give up less than one atom of pending profit; the shares that become locked keep their part."],
      [23, "pay >= minimumQuote."],
      [24, "When lock > 0: curve.lockEpoch < 18,446,744,073,709,551,615 (the last epoch number is never used for a lock, so a settlement can always count on)."],
      [25, "When lock > 0: lockLot is PDA lockLot of (curve, holder, curve.lockEpoch, lot)."],
      [26, "When lock > 0: lockLot has no data (the holder has not used this lot number in this lock epoch)."],
      [27, "When lock > 0: curve.lockedShares + lock <= 18,446,744,073,709,551,615."],
      [28, "When lock > 0: create lockLot (104 bytes, owner Launch) by the procedure of SPEC 4.3."],
      [29, "Token Burn of shares from holderShares (authority holder); when pay > 0, Core WithdrawCollateral of pay to holderQuote (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one."],
      [30, "After the CPIs: share mint supply = A - shares; portfolio.capital = F - pay; holderQuote balance = balance before + pay."],
    ],
    calls: [
      [28, "lock > 0", [
        ["system.transfer",null,"the target holds less than the rent-exempt minimum","holder","lockLot"],
        ["system.allocate",null,null,"lockLot"],
        ["system.assign",null,null,"lockLot"],
      ]],
      [29, null, [
        ["token.burn",null,null,"holderShares","shareMint","holder"],
        ["core.withdrawCollateral",7,"pay > 0 and the portfolio has no leg slot with active != 0 and side != 0","dex","portfolio","curve","holderQuote","quoteMint","dexVault","tokenProgram"],
        ["core.withdrawCollateral",8,"pay > 0 and the portfolio has a leg slot with active != 0 and side != 0","dex","portfolio","curve","holderQuote","quoteMint","dexVault","tokenProgram","market"],
      ]],
    ],
    accounts: [
      [0,"holder","signer",true,true,false],
      [1,"curve","typed",true,false,false],
      [14,"lockLot","pda",true,false,false],
    ],
    effects: [
      "curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).",
      "When lock > 0. Lot: every byte zero, then magic, bump, lot, epoch = curve.lockEpoch, curve, holder, start = curve.lockedShares (before this redemption), shares = lock, collected = 0. Curve: lockedShares += lock.",
    ],
  },
  settleLocked: {
    order: ["InvalidInstructionData",901,"MissingRequiredSignature",901,900,901,901,901,"callee","callee",904,"callee",901,922,905,906,927,929,912,"callee",904,"create"],
    rules: [
      [8, "releaseEscrow = curve.releaseEscrow; systemProgram is the System program; lockEpochEnd is PDA lockEpochEnd of (curve, curve.lockEpoch) and has no data."],
      [12, "When the market is live (SPEC 4.5), its status byte is 2 (Resolved) and the portfolio has a leg slot with active != 0 and marketId = curve.marketId: Core ClaimResolved for the portfolio (cpi core.claimResolved). Otherwise no CPI."],
      [18, "L > 0, I = 0 and F = E, with the pool values of SPEC 10.1, read after the checks above: A = share mint supply, L = curve.lockedShares, T = A + L, F = portfolio.capital, E = F + portfolio.totalLockedMm, I = portfolio.totalIm, residual = the sum of posPnl over the leg slots with active != 0, Q = 0 when I > floor(E / 5), else min(F, E - 5 x I), and reserve = E - Q: the pool holds locked shares and is flat (no initial margin and no locked margin, so the reserve is 0)."],
      [19, "residual = 0: no profit of the pool is pending (in a Resolved market it was claimed by the check above)."],
      [20, "When pay > 0, where pay = floor(L x E / T): Core WithdrawCollateral of pay to releaseEscrow (owner curve; cpi core.withdrawCollateral), with seven accounts when the portfolio has no leg with a position and with the market as eighth account when it has one."],
      [21, "After the CPI: portfolio.capital = F - pay and releaseEscrow balance = balance before + pay."],
      [22, "Create lockEpochEnd (32 bytes, owner Launch) by the procedure of SPEC 4.3."],
    ],
    calls: [
      [12, null, [
        ["core.claimResolved",null,"the market is live and Resolved and the portfolio has the leg slot","dex","market","portfolio"],
      ]],
      [20, null, [
        ["core.withdrawCollateral",7,"pay > 0 and the portfolio has no leg slot with active != 0 and side != 0","dex","portfolio","curve","releaseEscrow","quoteMint","dexVault","tokenProgram"],
        ["core.withdrawCollateral",8,"pay > 0 and the portfolio has a leg slot with active != 0 and side != 0","dex","portfolio","curve","releaseEscrow","quoteMint","dexVault","tokenProgram","market"],
      ]],
      [22, null, [
        ["system.transfer",null,"the target holds less than the rent-exempt minimum","payer","lockEpochEnd"],
        ["system.allocate",null,null,"lockEpochEnd"],
        ["system.assign",null,null,"lockEpochEnd"],
      ]],
    ],
    accounts: [
      [0,"payer","signer",true,true,false],
      [1,"curve","typed",true,false,false],
      [13,"releaseEscrow","stored",true,false,false],
      [14,"lockEpochEnd","pda",true,false,false],
    ],
    effects: [
      "curve.feeCarry = carry (the remainder of the fee split, below 10,000, carried to the next settlement).",
      "lockEpochEnd: every byte zero, then magic, epoch = curve.lockEpoch, shares = L, quote = pay. Curve: lockedShares = 0; lockEpoch += 1.",
    ],
  },
  collectLocked: {
    order: ["InvalidInstructionData",901,"MissingRequiredSignature",901,901,930,901,929,904,"callee",904],
    rules: [
      [1, "Opcode 14 with 8 accounts and 1 data byte."],
      [2, "No account appears twice in the account list."],
      [3, "holder is a signer."],
      [4, "curve is owned by Launch, 408 bytes, magic PUCURVE3."],
      [5, "lockLot is writable, owned by Launch, 104 bytes, magic PULOT001, with lot.curve = the curve and lot.holder = holder, and it is PDA lockLot of (curve, holder, lot.epoch, lot.lot); releaseEscrow = curve.releaseEscrow; quoteMint = QUOTE_MINT; tokenProgram is SPL Token and executable."],
      [6, "lot.collected = 0."],
      [7, "lockEpochEnd is PDA lockEpochEnd of (curve, lot.epoch)."],
      [8, "lockEpochEnd has data (the epoch is settled): it is owned by Launch, 32 bytes, magic PULEND01, and its epoch field = lot.epoch."],
      [9, "a + lot.shares <= U, where a = lot.start and U = lockEpochEnd.shares."],
      [10, "When due > 0, where, with P = lockEpochEnd.quote and b = a + lot.shares, in exact arithmetic (the products are below 2^128): due = floor(P x b / U) - floor(P x a / U): Token TransferChecked of due from releaseEscrow to holderQuote (authority curve, 6 decimals)."],
      [11, "After the transfer: releaseEscrow balance = balance before - due."],
    ],
    calls: [
      [10, null, [
        ["token.transferChecked",null,"due > 0","releaseEscrow","quoteMint","holderQuote","curve"],
      ]],
    ],
    accounts: [
      [0,"holder","signer",false,true,false],
      [1,"curve","typed",false,false,false],
      [2,"lockLot","pda",true,false,false],
      [3,"lockEpochEnd","pda",false,false,false],
      [4,"releaseEscrow","stored",true,false,false],
      [5,"holderQuote","userToken",true,false,false],
    ],
    effects: [
      "lot.collected = 1. No field of the curve changes.",
    ],
  },
};

const lockLayouts = {
  lockLot: {
    size: 104,
    createdBy: "launch.redeem",
    seeds: [["ascii","lot_"],["pubkey","curve"],["pubkey","holder"],["u64le","lock epoch"],["u32le","lot"]],
    fields: [
      ["magic","u64",0],
      ["bump","u8",8],
      ["collected","u8",9],
      ["reserved","bytes[2]",10],
      ["lot","u32",12],
      ["epoch","u64",16],
      ["curve","pubkey",24],
      ["holder","pubkey",56],
      ["start","u64",88],
      ["shares","u64",96],
    ],
  },
  lockEpochEnd: {
    size: 32,
    createdBy: "launch.settleLocked",
    seeds: [["ascii","lend"],["pubkey","curve"],["u64le","lock epoch"]],
    fields: [
      ["magic","u64",0],
      ["epoch","u64",8],
      ["shares","u64",16],
      ["quote","u64",24],
    ],
  },
};

const opcode = ['opcode', 'u8', 0, 1];
const lockData = {
  redeem: [opcode, ['shares', 'u64', 1, 8], ['minimumQuote', 'u64', 9, 8],
    ['flags', 'u8', 17, 1], ['lot', 'u32', 18, 4]],
  settleLocked: [opcode],
  collectLocked: [opcode],
};
const curveLocks = [
  ['releaseEscrow', 'pubkey', 288, 32],
  ['lockedShares', 'u64', 392, 8],
  ['lockEpoch', 'u64', 400, 8],
];
const fieldLayout = ({name, type, offset, size}) => [name, type, offset, size];

export function checkLockLifecycle(instructions, accounts, pdas, errors) {
  const curve = accounts.find(a => a.id === 'curve');
  const fields = curve?.fields.filter(f => curveLocks.some(([name]) => name === f.name));
  if (!same(fields?.map(fieldLayout), curveLocks)) errors.push('accounts.curve: lock lifecycle layout differs');
  for (const [name, required] of Object.entries(lockInstructions)) {
    const id = `launch.${name}`;
    const ix = instructions.find(i => i.id === id);
    if (!ix) {
      errors.push(`${id}: lock lifecycle instruction is missing`);
      continue;
    }
    if (lockData[name] && !same(ix.data.map(fieldLayout), lockData[name])) {
      errors.push(`${id}: lock lifecycle data differs`);
    }
    if (required.order && !same(ix.checks.map(c => c.error), required.order)) errors.push(`${id}: lock lifecycle check order differs`);
    if (!same(ix.effects, required.effects)) errors.push(`${id}: lock lifecycle effects differ`);
    for (const [n, rule] of required.rules ?? []) {
      if (ix.checks[n - 1]?.rule !== rule) errors.push(`${id}: lock lifecycle rule ${n} differs`);
    }
    for (const [n, when, invocations] of required.calls ?? []) {
      const c = ix.checks[n - 1];
      const actual = c?.cpi?.map(x => [x.contract, x.form ?? null, x.when ?? null, ...Object.values(x.accounts ?? {})]);
      if ((c?.when ?? null) !== when || !same(actual, invocations)) errors.push(`${id}: lock lifecycle CPI ${n} differs`);
    }
    for (const [index, account, ...meta] of required.accounts) {
      const a = ix.accounts[index];
      if (!a || !same([a.name, a.kind, a.writable, a.signer, Boolean(a.optional)], [account, ...meta])) {
        errors.push(`${id}: lock lifecycle account ${account} differs`);
      }
    }
  }
  for (const [id, expected] of Object.entries(lockLayouts)) {
    const a = accounts.find(x => x.id === id);
    if (a?.size !== expected.size || a?.owner !== 'LAUNCH_PROGRAM' || a?.pda !== id ||
        !same(a?.fields.map(f => [f.name, f.type, f.offset]), expected.fields)) {
      errors.push(`accounts.${id}: lock lifecycle layout differs`);
    }
    const p = pdas.find(x => x.id === id);
    if (p?.program !== 'LAUNCH_PROGRAM' || p?.createdBy !== expected.createdBy || p?.holds !== `accounts.${id}` ||
        !same(p?.seeds.map(s => [s.kind, s.value]), expected.seeds)) {
      errors.push(`pdas.${id}: lock lifecycle seeds or derivation differ`);
    }
  }
}
