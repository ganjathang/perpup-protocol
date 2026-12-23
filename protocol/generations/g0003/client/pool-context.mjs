// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Every account an instruction on a pool names. They follow from the pool and from the record of the
// release that made it, never from the release that is the head today: a market keeps its programs.
import {oracleAuthorityAddress, rewardRecipientAddress} from './addresses.mjs';

/** `release` and `pool` are decoded records, `poolKey` is the address of the pool. */
export function poolContext(release, poolKey, pool) {
  return {
    ...pool, pool: poolKey, wrapper: release.wrapper, core: release.component0, adapterProgram: release.component1, matcherProgram: release.component2,
    feedProgram: release.feedProgram, quoteMint: release.quoteMint, tokenProgram: release.tokenProgram, vault: release.vault, dex: release.preState,
    rewardRecipient: rewardRecipientAddress(release.wrapper, poolKey), oracleAuthority: oracleAuthorityAddress(release.component1, pool.adapter),
  };
}
