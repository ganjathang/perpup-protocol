// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Curve instructions that differ from the released ones. The others are in ../../../g0003/client/instructions/curve.mjs.
import {open as released} from '../../../g0003/client/instructions/curve.mjs';
import {pack} from '../bytes.mjs';

/**
 * Bound to the target and the fee that the opener saw: `terms` of `newCurve`, from the same read. The Curve refuses the
 * opening (1199) if the config holds other values by then. The caller shows them and passes them on; nothing here reads
 * them again.
 */
export function open(platform, {target, feeBps, ...opening}) {
  const ix = released(platform, opening);
  return {...ix, data: Buffer.concat([ix.data, pack(['u64', target], ['u64', feeBps])])};
}
