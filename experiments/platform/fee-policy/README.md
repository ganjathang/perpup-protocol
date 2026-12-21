<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Platform experiment: fee and spread policy fixtures

**Experimental · Devnet only · Unreleased.** Offline expected values for issue #5. Nothing here is deployed or part of a released generation.

Run from this package directory with Node.js 22 or later and npm.

```sh
npm --offline --no-update-notifier test
```

The command runs the built-in Node.js tests and regenerates all four JSON fixtures after they pass. The package has zero dependencies. Fixture generation uses the policy and source constants transcribed into this package, so it runs with this directory alone.

## Using the fixtures in the on-chain run

Each file has `schemaVersion: 1`. Amounts handled as BigInt in the model use decimal strings in JSON, including fee atoms, fee shares, carries and lamports. Spread settings and context sizes and versions use JSON integers.

| Fixture | How to use it |
| --- | --- |
| [spread-matrix.json](fixtures/spread-matrix.json) | Merge `matcherDefaults` into each combination and compare the scalar init verdict. `fixedSkewFailures` contains those same inputs with skew set to 18. For boundary vectors, merge each row's `overrides` onto `boundaryBase`. `spreadPolicyAccepts` checks the four confirmed spread fields. `matcherAccepts` checks decoded matcher scalars. `accepted` requires both. Rejection strings identify the first failing model check. |
| [fee-split-vectors.json](fixtures/fee-split-vectors.json) | Use `vectors` for direct settlement comparisons and replay `policySequence` from its initial state, feeding each returned state into the next step. `balanceBoundaryCases` exercises the exact u64 destination limits. The two rejection lists cover invalid input and overflow. Negative and over-width inputs are deliberate rejection examples. |
| [trader-cost.json](fixtures/trader-cost.json) | Compare the indicative cost of increasing pool inventory for each spread setting **before dynamic parts**. Each row gives base spread, the matcher-added pool opening fee and the trader's opening fee. The fixed opening fees are 10 bps each. |
| [rotation-accounting.json](fixtures/rotation-accounting.json) | Begin with context version 0, compare allocations and incremental funding for versions 1 through 100, then compare the totals with and without the initial context. Verify the rent parameters and retention of retired contexts in the on-chain run. |

The matcher transcription covers decoded scalar checks and wire widths. The on-chain run supplies valid instruction envelopes, accounts, descriptors and runtime state. Impact stays at 10 bps and maximum mark move stays at 75 bps in the fixture baseline. The 75 bps constant is a market price-band setting. Trader-cost rows exclude dynamic pricing, atom rounding and fill acceptance.

## Fee and rent arithmetic

Fee amounts are eligible trading fee atoms after any upstream reward or buffer filtering. The model checks the two destination balances as u64. For each settlement, let `F` be the eligible fee atoms, `S` the old treasury share, and `C` the incoming LP carry. The numerator is `F × (10,000 − S) + C`. The LP receives the quotient by 10,000, the next LP carry is the remainder, and the treasury receives `F − LP`. The new treasury share applies after settlement. Carry uses numerator units of 1/10,000 of an atom.

Whole-atom conservation is `LP + treasury = F`. Let `ΔC = carryOut − carryIn`. Exact allocation is `10,000 × LP + ΔC = F × (10,000 − S)` and `10,000 × treasury − ΔC = F × S`. The carry is an allocation between the two recipients.

The assumed rent-exempt funding is `(data bytes + 128) × 3,480 × 2` lamports. Each rotation allocates 1,856 data bytes and funds the new account with 13,808,640 lamports under this assumption. The model retains the retired contexts and counts account funding. Transaction fees and other operating costs fall outside the calculation.

## Source references

- Policy under test and acceptance criteria: issue #5 of this repository.
- Generation 2 constants: `protocol/generations/g0002/spec/terms.json`. Split, carry and settlement: `protocol/generations/g0002/sources/launch/PoolMath.lean` L94–97 and `Launch.lean` L225–279. Context allocation and rebinding: `Graduate.lean` L550–583.
- Matcher context size, scalar loads and initialization constraints: `Percolator/OracleAmmMatcher.lean` L73, L81, L809–844 of upstream Percolator Lean at commit `68dc15ae`. `Percolator/Layout.lean` L25, L34 give the basis-point denominator and the number of legs.

See [RESULT.md](RESULT.md) for counts, findings and verification status.
