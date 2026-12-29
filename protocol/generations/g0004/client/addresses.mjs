// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every address that this version's client names. A slot, a curve and a market record belong to an offer (`offerKey` of
// `offer.mjs`), a pool to its curve. Addresses with the seeds of the released line come from its module.
import {findProgramAddress} from '../../../../client/lib/solana.mjs';
import {pack} from './bytes.mjs';
import {curveSeeds, marketSeeds, poolSeeds, slotSeeds} from './offer.mjs';

export const SYSTEM_PROGRAM = '11111111111111111111111111111111';
export const TOKEN_PROGRAM = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const INSTRUCTIONS_SYSVAR = 'Sysvar1nstructions1111111111111111111111111';
export const ATA_PROGRAM = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';
export const COMPUTE_BUDGET_PROGRAM = 'ComputeBudget111111111111111111111111111111';

export {CLOCK_SYSVAR, configAddress, mintRefAddress, priceAddress, releaseAddress, shareMintAddress} from '../../g0003/client/addresses.mjs';
export {curveAddresses as releasedCurveAddresses, poolAddresses as releasedPoolAddresses} from '../../g0003/client/addresses.mjs';

const derive = (program, tag, ...seeds) => findProgramAddress([Buffer.from(tag), ...seeds], program);
const key = value => pack(['key', value]);

export const slotAddress = (register, offer) => findProgramAddress(slotSeeds(key(offer)), register).address;
export const marketRecordAddress = (register, offer, epoch) => findProgramAddress(marketSeeds(key(offer), epoch), register).address;

/** The curve of an offer and an epoch, and its two escrows. */
export function curveAddresses(curveProgram, offer, epoch) {
  const curve = findProgramAddress(curveSeeds(key(offer), epoch), curveProgram).address;
  const own = tag => derive(curveProgram, tag, key(curve)).address;
  return {curve, escrow: own('escr'), feeEscrow: own('fesc')};
}

export const vaultAddress = (core, dex) => derive(core, 'dvlt', key(dex)).address;
/** The key that a market names as its price key, for the Adapter whose account is `adapter`. */
export const oracleAuthorityAddress = (adapterProgram, adapter) => derive(adapterProgram, 'orac', key(adapter)).address;

export const reservedMarketAddress = (wrapper, pool, number) => derive(wrapper, 'mrkt', key(pool), pack(['u64', number])).address;

const poolPda = (wrapper, curve, epoch) => findProgramAddress(poolSeeds(curve, epoch), wrapper);
export const poolAddress = (wrapper, curve, epoch) => poolPda(wrapper, curve, epoch).address;

/** Every address of the pool of the curve account `curve` with its epoch and of its reservation `number`, with the bumps in the Wrapper's order. */
export function poolAddresses(wrapper, adapterProgram, curve, epoch, number) {
  const pool = poolPda(wrapper, curve, epoch);
  const own = tag => derive(wrapper, tag, key(pool.address));
  const numbered = tag => derive(wrapper, tag, key(pool.address), pack(['u64', number]));
  const reserveReceiver = own('escr');
  const market = numbered('mrkt');
  const adapterState = numbered('adpt');
  const found = {
    pool, reserveReceiver, market, adapterState, oracleAuthority: derive(adapterProgram, 'orac', key(adapterState.address)),
    rewardRecipient: own('rwrd'), portfolio: own('pfl_'), matcherContext: derive(wrapper, 'mctx', key(pool.address), pack(['u32', 0])),
    depositEscrow: own('desc'), shareEscrow: own('sesc'), releaseEscrow: own('resc'), feeEscrow: own('fesc'),
  };
  return {...Object.fromEntries(Object.entries(found).map(([name, {address}]) => [name, address])), number, bumps: Object.values(found).map(({bump}) => bump)};
}

export const requestAddress = (wrapper, pool, user, nonce) => derive(wrapper, 'lprq', key(pool), key(user), pack(['u32', nonce])).address;
export const lotAddress = (wrapper, pool, holder, number) => derive(wrapper, 'lot_', key(pool), key(holder), pack(['u32', number])).address;
export const epochEndAddress = (wrapper, pool, epoch) => derive(wrapper, 'lend', key(pool), pack(['u64', epoch])).address;

export const tokenAccountOf = (owner, mint) =>
  findProgramAddress([owner, TOKEN_PROGRAM, mint].map(key), ATA_PROGRAM).address;
