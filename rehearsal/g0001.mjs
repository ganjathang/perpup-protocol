// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
// Local synthetic G1 full-binary funding rehearsal. No remote endpoint or user key input.
import {tradeFixture} from './g0001-trade.mjs';
import {fixtureRound} from './g0001-feed.mjs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {Keypair, encodeBase58, keyBytes, findProgramAddress, sendAndConfirm} from '../client/lib/solana.mjs';
import {associatedTokenAddress, LOADER, SYSTEM_PROGRAM, TOKEN_PROGRAM, build, decodeProgramData, programDataAddress} from '../client/lib/perpup.mjs';
import {DEX_SIZE, genesisAccount, initDexArgs, initDexInstruction, mintAccountJson, validatorArgs} from '../protocol/generations/curve-first-1/release/rehearse-lib.mjs';
import {assertAgave, startOwnedValidator, stopValidator} from './validator.mjs';

/**
 * --trade extends --graduate with an exact long, a close, and full LP
 * redemption at the capital plus accrued LP fee share. The trader receives
 * 20 local USDC as margin. Its remaining collateral stays in its portfolio.
 *
 * The web test can supply beforeOpen to authorize Open in the browser after
 * funding the local holder. After freeze, call the afterOpen context's
 * graduate() then the result's tradeRoundTrip(submit). The submit callback
 * receives setup, open and close instruction lists, with arrays of bytes.
 * Wait for a confirmed result from the throwaway holder before returning.
 * The fixture payer allocates the trader portfolio and drives the oracle.
 * The browser owns redemption. Without submit, the CLI signs the trade.
 */
export async function rehearse({webHolder, beforeOpen, afterOpen, runTrade = false, runGraduate = false, fastSlots = false, rpcPort = 21989} = {}) {
  if (afterOpen) assert.equal(keyBytes(webHolder).length, 32);
  const version = assertAgave();
  assert.ok(Number.isInteger(rpcPort) && rpcPort >= 1024 && rpcPort <= 65475);
  const label = byte => encodeBase58(Buffer.alloc(32, byte));
  const core = '11111111111111111111111111111112';
  const launch = label(0x4c);
  const dex = '11111111111111111111111111111116';
  const quoteMint = '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU';
  const programs = [
    ['CORE', core], ['FEED', '11111111111111111111111111111113'],
    ['MATCHER', '11111111111111111111111111111114'], ['ADAPTER', '11111111111111111111111111111115'],
    ['LAUNCH', launch],
  ].map(([role, id]) => {
    const elf = process.env[`PERPUP_GRADUATE_${role}_ELF`];
    const bytes = readFileSync(elf);
    assert.equal(createHash('sha256').update(bytes).digest('hex'), process.env[role + '_SHA256'], role);
    return {role, id, bytes, elf};
  });
  const payer = Keypair.generate();
  const mint = label(0x4e);
  const target = 500_000_000n;
  const rent = size => (128 + size) * 6960;
  const tmp = mkdtempSync(join(tmpdir(), 'g0001-local-'));
  const ledger = join(tmp, 'ledger');
  const accountFiles = [
    mintAccountJson(quoteMint, {decimals: 6, mintAuthority: payer.publicKeyBytes,
      freezeAuthority: Keypair.generate().publicKeyBytes, lamports: rent(82)}),
    genesisAccount(dex, core, Buffer.alloc(DEX_SIZE), rent(DEX_SIZE)),
  ].map(account => {
    const file = join(tmp, account.pubkey + '.json');
    writeFileSync(file, JSON.stringify(account));
    return {address: account.pubkey, file};
  });
  const args = validatorArgs({ledger, rpcPort, programs, accountFiles, mint: payer.publicKey});
  args.push('--bind-address', '127.0.0.1');
  // Exercise the real slot-based wind-down threshold without changing program constants.
  // Never accelerate the separate wall-clock reopening test.
  if (fastSlots) args.push('--ticks-per-slot', '8');
  const {conn, child, genesis} = await startOwnedValidator({ledger, rpcPort, args});
  try {
    for (const {id, bytes, role} of programs) {
      const program = await conn.getAccountInfo(id);
      assert.ok(program.executable && program.owner === LOADER);
      const data = decodeProgramData((await conn.getAccountInfo(programDataAddress(program.data))).data);
      assert.ok(data.authority === null || data.authority === SYSTEM_PROGRAM);
      assert.ok(data.bytes.subarray(0, bytes.length).equals(bytes) && data.bytes.subarray(bytes.length).every(b => b === 0), role);
    }
    console.log(version, '5 ELF matches');
    const send = (ix, signers = []) => sendAndConfirm(conn, Array.isArray(ix) ? ix : [ix], payer, signers);
    const init = initDexArgs({terms:{launch:{quoteDecimals:6}}}, {core, dex, quoteMint});
    await send(initDexInstruction(init, payer.publicKey));
    console.log('InitDex passed');
    const pda = (tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], launch).address;
    const curve = pda('curv', keyBytes(mint), Buffer.alloc(2));
    const [shareMint, escrow, fees] = ['shar','escr','fesc'].map(tag => pda(tag, keyBytes(curve)));
    const ix = (keys, data, readonly) => ({
      programId: launch, data,
      keys: keys.map((pubkey, i) => ({pubkey, isSigner: i === 0, isWritable: !readonly.includes(i)})),
    });
    const read = async address => (await conn.getAccountInfo(address)).data;
    const terms = {quoteMint, dex, treasuryOwner: '11111111111111111111111111111117',
      programs: Object.fromEntries(programs.map(({role, id}) => [role.toLowerCase(), id]))};
    if (afterOpen) {
      const quote = associatedTokenAddress(webHolder, quoteMint);
      await send([build.transfer(payer.publicKey, webHolder, 1_000_000_000n),
        build.createAta(payer.publicKey, webHolder, quoteMint),
        build.mintTo(quoteMint, quote, payer.publicKey, 600_000_000n)]);
      assert.equal((await read(quote)).readBigUInt64LE(64), 600_000_000n);
    }
    if (beforeOpen) {
      assert.ok(afterOpen);
      await beforeOpen({url: `http://127.0.0.1:${rpcPort}`, genesis, terms, mint, curve, epoch: 0});
    } else await send(ix([payer.publicKey, pda('mnts', keyBytes(mint)), curve, shareMint, escrow, fees,
      quoteMint, TOKEN_PROGRAM, SYSTEM_PROGRAM, dex, init.dexVault],
      Buffer.concat([Buffer.of(0), keyBytes(mint), Buffer.of(0)]), [6,7,8,9,10]));
    const fresh = await read(curve);
    assert.equal(fresh.length, 408);
    assert.equal(fresh.readBigUInt64LE(144), target);
    console.log('Open passed');
    const publish = fixtureRound({programId: terms.programs.feed, payer: payer.publicKey,
      mint, pools: [label(0x5f), label(0x60)], send, read});
    async function graduate() {
      assert.equal((await read(curve))[8], 1, 'frozen curve required');
      const {feed} = await publish({aggregate: true});
      const [market, adapter, portfolio, matcher, release] =
        ['mrkt','adpt','pfl_','mctx','resc'].map(tag => pda(tag, keyBytes(curve)));
      const oracle = findProgramAddress([Buffer.from('orac'), keyBytes(adapter)], terms.programs.adapter).address;
      const limit = Buffer.alloc(5);
      limit[0] = 2;
      limit.writeUInt32LE(500_000, 1);
      await send([{programId: 'ComputeBudget111111111111111111111111111111', keys: [], data: limit},
        ix([payer.publicKey, curve, SYSTEM_PROGRAM, TOKEN_PROGRAM, core, terms.programs.adapter, terms.programs.matcher,
          quoteMint, escrow, shareMint, dex, init.dexVault, market, oracle, adapter, portfolio, matcher, release,
          feed, fees], Buffer.of(6), [2,3,4,5,6,7,9,13,18])]);
      const state = await read(curve);
      assert.equal(state[8], 2);
      assert.equal(encodeBase58(state.subarray(320,352)), feed);
      assert.equal(state.readBigUInt64LE(360), 10_000_300n);
      assert.equal((await read(market)).readBigUInt64LE(80), 10_000_300n);
      const tradeRoundTrip = tradeFixture({terms, dexVault:init.dexVault, feed, market, portfolio, matcher, adapter,
        oracle, payer, webHolder, send, read, publish, conn});
      return {feed, market, portfolio, release, tradeRoundTrip};
    }
    if (afterOpen) {
      return await afterOpen({graduate, publish, url: `http://127.0.0.1:${rpcPort}`, genesis, terms, mint, curve, epoch: 0});
    }
    async function token(asset) {
      const a = Keypair.generate();
      await send([build.createAccount(payer.publicKey, a.publicKey, await conn.getMinimumBalanceForRentExemption(165),
        165, TOKEN_PROGRAM), build.initTokenAccount(a.publicKey, asset, payer.publicKey)], [a]);
      return a.publicKey;
    }
    const quote = await token(quoteMint);
    const shares = await token(shareMint);
    await send(build.mintTo(quoteMint, quote, payer.publicKey, target * 4n));
    const amount = async id => (await read(id)).readBigUInt64LE(64);
    async function trade(op, size, firstBuy = false) {
      const data = Buffer.alloc(op === 3 ? 18 : 17);
      data[0] = op;
      data.writeBigUInt64LE(size, 1);
      data.writeBigUInt64LE(1n, 9);
      const action = ix([payer.publicKey, curve, shareMint, shares, quoteMint, escrow, quote, fees, TOKEN_PROGRAM],
        data, [0,4,8]);
      if (firstBuy) {
        const treasury = associatedTokenAddress(terms.treasuryOwner, quoteMint);
        const reset = ix([curve, shareMint, escrow, quoteMint, treasury, TOKEN_PROGRAM, fees],
          Buffer.from([11,0]), [1,3,5]);
        reset.keys[0].isSigner = false;
        await send([build.createAta(payer.publicKey, terms.treasuryOwner, quoteMint), reset, action]);
      } else await send(action);
      assert.equal(await amount(quote) + await amount(escrow) + await amount(fees), target * 4n);
      assert.equal((await read(shareMint)).readBigUInt64LE(36), await amount(shares));
    }
    await trade(1, target / 2n, true);
    const bought = await amount(shares);
    const before = await amount(quote);
    assert.ok(bought > 0n && before < target * 4n);
    await trade(3, bought / 2n);
    assert.equal(await amount(shares), bought - bought / 2n);
    assert.ok(await amount(quote) > before);
    await trade(1, target * 2n);
    assert.equal(await amount(escrow), target);
    assert.equal((await read(curve))[8], 1);
    console.log('Buy, partial sell, capped buy and freeze passed');
    if (runGraduate || runTrade) {
      const {market, portfolio, feed, tradeRoundTrip} = await graduate();
      console.log('Graduate passed', market);
      if (runTrade) {
        console.log('Trade passed', await tradeRoundTrip());
        const size = await amount(shares);
        const initial = await amount(quote);
        const capital = (await read(portfolio)).readBigUInt64LE(88);
        const accrued = (await read(market)).readBigUInt64LE(304);
        const carry = (await read(curve)).readBigUInt64LE(384);
        const expected = capital + (accrued * 8_000n + carry) / 10_000n;
        assert.ok(expected > 0n && accrued > 0n);
        const lot = pda('lot_', keyBytes(curve), payer.publicKeyBytes, Buffer.alloc(8), Buffer.alloc(4));
        const redemption = Buffer.alloc(22);
        redemption[0] = 7;
        redemption.writeBigUInt64LE(size, 1);
        redemption.writeBigUInt64LE(expected, 9);
        await send(ix([payer.publicKey, curve, shareMint, market, portfolio, feed, pda('rwrd', keyBytes(curve)),
          fees, dex, init.dexVault, quoteMint, TOKEN_PROGRAM, core, shares, lot, quote, SYSTEM_PROGRAM],
          redemption, [5,6,10,11,12,16]));
        assert.equal(await amount(shares), 0n);
        const payout = await amount(quote) - initial;
        assert.equal(payout, expected);
        console.log('Redeem passed', payout);
      }
    }
  } finally {
    await stopValidator(child);
    rmSync(tmp, {recursive:true, force:true});
  }
}

if (import.meta.main) await rehearse({runTrade: process.argv.includes('--trade'), runGraduate: process.argv.includes('--graduate')});
