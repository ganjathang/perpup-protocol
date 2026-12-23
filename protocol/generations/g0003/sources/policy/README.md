<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Policy

The numbers and formulas of release R1 (`../../spec/INTERFACE.md`, section 12). Wrapper and Verifier compile the same file; Register
and Curve contain none of it, except that the treasury owner has to be the Curve's.

| Path | Content |
| --- | --- |
| `PerpUpG0003/Policy.lean` | Constants, then the capacity formulas |
| `generate.mjs` | The source of one build: a release gets its own treasury owner. The generators of Wrapper and Verifier call it |
| `commitment.mjs` | Hash over the names and values of all constants. It is stored in `ReleaseV1.policy` |
| `proofs/` | Theorems about the formulas and about the Verifier's 64-bit comparisons |
| `proofs/trader/` | What a trader can lose, gets paid and can be closed, joined from upstream's Core theorems; needs the built upstream |

```bash
node --test         # commitment and treasury owner
proofs/check.sh     # needs the Lean toolchain on PATH
```

- **Slot counts come from `../slots.mjs`.** Change the time or the slot time there; its test compares every program constant with the table.
- **The commitment covers values, not code.** Raise `FORMULAS` with every change of a formula, otherwise two different policies have
  the same hash.
- **The treasury owner is a release input.** `Policy.lean` holds the test key of the drafts as four words. A release replaces them before the
  commitment is taken.
- **What the release build compares.** The treasury owner has to equal the one in the identities generated for the supplied Curve
  build directory. This does not show that the directory belongs to the Curve program selected for deployment, and each build is
  checked alone. Qualification separately verifies the selected Curve program, and that Wrapper, Verifier and the release record
  carry the same policy commitment, before the release is proposed.
- A constant must have the form `abbrev NAME : UIntN := decimal`. Another form stops the build.

## Theorems

They speak about definitions in `proofs/PolicyModel.lean`. No theorem connects these with a compiled program, and none says that the
limits are economically sufficient.

| Theorem | In plain words |
| --- | --- |
| `risk_base_bounds`, `inventory_value`, `fill_value` | The risk base is at most the pool's equity and 15 % of the depth; the largest inventory is worth at most a fifteenth of the equity, the largest order a ninetieth |
| `ceiling_value` | The open-interest ceiling is worth at most a seventy-fifth of the depth and 10^14 atoms |
| `capacity_monotone` | More equity or depth never lowers a limit |
| `capacity_fits` | For a total depth below 2^64 and a price of at least 10,000,000 atoms per lot, the listed quotients fit 64 bits: depth risk, its 4/45 part, inventory, fill and open-interest quantity. It says nothing about the products before the division, which can need more than 64 bits; the program uses the wide multiply-divide of lean-svm for them |
| `ceiling_exists`, `empty_reserve_has_no_capacity` | Where an order size exists a ceiling exists; an empty reserve has no order size |
| `share_value` | With at least as many share atoms as reserve atoms, a holding is worth at most one quote atom per share atom at graduation |
| `confident_iff` | For an eligible price the confidence test is exactly "at most 5 %"; nothing wraps |
| `timely_iff` | The wrapping time test accepts exactly -60 s to +30 s, for a clock of at least 60 and below 2^62 and any signed 64-bit observation time |
| `armed_iff` | The wrapping age test is below 1,200 exactly in the 1,200 s after an arming, for a clock below 2^62 and an arming time below 2^63. The flag is not part of the theorem |
| `pre_state_exact` | If reserve plus buffer does not overflow, and balance, capital and buffers are at least what is subtracted, the three subtractions are exact. It does not rebuild the DEX account and proves nothing about the commitment |
