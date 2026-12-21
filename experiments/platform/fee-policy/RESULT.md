<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Fee and spread policy fixtures: result

**PASS offline.** All 12 Node.js tests passed and the command generated four deterministic JSON fixtures. An independent Python calculation checked the serialized spread matrix, fee arithmetic and share-change sequence, indicative costs and aggregate rotation rent.

| Check | Result |
| --- | --- |
| Confirmed spread grid | 126 of 126 pass upstream matcher scalar checks with `min(18, base + reduce)` and zero cross beta |
| Fixed skew at 18 bps | 63 pass, 63 fail. Every failure has `base + reduce < 18` |
| Spread boundaries | 38 cases. Eight pass both checks, 23 fail the matcher check and seven fail only the confirmed spread policy |
| Fee split | 252 split vectors, two exact-u64 balance cases, six rejected splits and four rejected policy changes |
| Fee properties | 20,005 conservation checks across all 4,001 treasury shares. 2,349 comparisons with the Generation 2 80/20 split |
| Policy changes | 100 successive changes settle at the old share and preserve the fractional allocation. The replay settles 786 atoms into 630 LP atoms and 156 treasury atoms, with 5,988 carry units at the end |
| Trader cost | 126 rows. Indicative cost runs from 25 to 45 bps before dynamic parts, with 35 bps at the Generation 2 setting |
| Matcher rotation | 100 new contexts, 185,600 new data bytes and 1,380,864,000 lamports of modeled funding |

## Conflicts and scope

The confirmed spread range has zero conflicts with the upstream scalar init checks under the confirmed skew rule. A fixed skew of 18 bps would violate `maxSkewBps + crossBetaBps <= baseSpreadBps + reduceSpreadBps` for the 63 inputs listed in the matrix. The matcher also accepts some values outside the confirmed policy, including base spread at 4 or 26 bps with compatible other inputs. The fixture records those policy rejections separately.

The 0–40% treasury share range passed the offline fee model. The Generation 2 source has a fixed 20% treasury share, so parity uses that share. The matcher and fee checks use decoded inputs and eligible fee atoms. Actual fills, runtime account validation, reward claims and the handling of capacity and existing exit requests during a spread refresh are integration checks of the on-chain run.

## Assumptions to verify on-chain

- Rent-exempt account funding uses `(1,856 + 128) × 3,480 × 2 = 13,808,640` lamports per context. Verify the overhead, rate and exemption threshold against the target runtime.
- The model allocates one context per rotation and retains each retired context. Including the starting context at version 0, that leaves 101 contexts, 187,456 data bytes and 1,394,672,640 lamports of modeled funding. Verify context retention and any rent recovery in the on-chain run.
- The trader table estimates base spread plus 10 bps embedded by the matcher for the pool opening fee plus the trader's own 10 bps opening fee. Actual quotes and fees depend on execution and rounding.
