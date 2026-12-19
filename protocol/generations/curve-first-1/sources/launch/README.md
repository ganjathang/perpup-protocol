<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Launch

The bonding curve and its single-transaction migration into an unmodified [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) market. Source: [`Launch.lean`](Launch.lean) (lean-svm, compiled with `--certify`). Program id on Devnet: `6CT9jddYSUeKZd3Zf14girMe3Mh93qmwsdvkJTCMpwZb`. No administrator, upgrade, parameter or PerpUp-signed instruction; every rule value and address is generated into `PerpUpCurveFirst.LaunchTerms` by [`gen-terms.mjs`](gen-terms.mjs) from `generation.json` and [`identities.json`](identities.json).

## Instructions

Accounts in order; `(W)` writable, `(S)` signer. Amounts are u64 little-endian atoms. Full layouts: [docs/ACCOUNTS.md](../../../../../docs/ACCOUNTS.md).

| Op | Name | Accounts | Data | Effect |
| --- | --- | --- | --- | --- |
| 0 | Open | payer (W,S), curve (W), share mint (W), escrow (W), quote mint, Token, System, Rent sysvar | `[0, mint:32]` | Creates the curve `["curv", mint]`, its share mint and escrow; payer pays rent |
| 1 | Buy | buyer (S), curve (W), share mint (W), buyer shares (W), quote mint, escrow (W), buyer quote (W), treasury quote (W), Token | `[1, amount, minimumShares]` | Spends up to the target, pays the 0.95 % fee to the treasury, mints shares; freezes at the target unless reopened |
| 1 | Buy with evidence | the nine above, then evidence A, evidence B, market feed | same | After a reopen, the purchase that reaches the target with valid evidence freezes the curve again |
| 3 | Sell | as Buy | `[3, shares, minimumQuote, flags]` | Burns shares, pays output minus fee; the last share takes the whole reserve; flag bit 0 accepts a zero payout |
| 5 | Reopen | curve (W) | `[5]` | Frozen to Open after 600 s of cluster time; moves no funds |
| 6 | Graduate | 27 accounts (payer (W,S), curve, programs, quote mint, escrow, share mint, DEX, DEX vault, the migration PDAs, market feed, evidence A and B, Rent, splitter escrow) | `[6]` | With fresh evidence: creates and initialises market, adapter, vault, portfolio, matcher context, receipt, vault fee and splitter escrow, deposits the reserve, phase Graduated |
| 7 | Claim | 20 accounts (holder (S), curve, share mint, holder shares, holder quote, Vault, vault, receipt, DEX, portfolio, vault authority, quote mint, DEX vault, Token, Core, market, fee splitter, recipient PDA, splitter escrow, treasury quote), 22 with matcher context and market feed | `[7, shares, minimumQuote, flags]` | Settles fees through the splitter, burns shares, withdraws the same fraction of the curve's vault receipt to the holder |

Opcodes 2 and 4 are unassigned. Every instruction has a fixed account count and data length; anything else fails with `invalidInstructionData`.

## Errors

900 bad state (phase), 901 bad account, 902 bad amount, 903 below the caller's minimum, 904 accounting mismatch, 905 bad evidence, 906 stale evidence, 907 same venue, 908 prices disagree, 909 too early to reopen, 910 pending withdrawal, 911 dust. Meanings: [docs/ERRORS.md](../../../../../docs/ERRORS.md).

## Invariants the code enforces

- One curve per mint (PDA address); the share mint's only authority is the curve.
- Before graduation the escrow holds at least the reserve, checked before and after every transfer; the reserve never exceeds the target.
- A buy never spends more than `amount`; a sale never pays more than the reserve; the last share takes the whole reserve.
- Graduate runs only at the target, only with evidence (two FEED records of distinct venues within 1 %, fresh, and the matching market feed), and only once.
- Claims redeem only from the curve's own vault receipt and settle the market's fees first.

## Known limits

- The Launch proofs are at the model and source-semantics levels ([docs/PROOFS.md](../../../../../docs/PROOFS.md)); the freeze at the target and "Open refuses an existing curve" are tested, not proved.
- `sysGetRent` cannot be certified by lean-svm at the pin; the Launch reads the Rent sysvar account ([`certify-repro/`](certify-repro/RentSysvar.lean)).
- Claims are limited by open positions in the vault; the price evidence is only as honest as the one publisher ([docs/TRUST.md](../../../../../docs/TRUST.md)).

## Build and test

`../../build.sh --profile release` builds and certifies this program with the release identities and checks [`proofs/`](proofs/README.md). LiteSVM tests: [`../../rehearsal/launch/launch_tests.rs`](../../rehearsal/launch/launch_tests.rs), run by `../../build.sh --profile draft --launch-test`. `signer-seeds/` reproduces a lean-svm compile pattern used here.
