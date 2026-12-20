<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Dual-prover comparison: Lean 4.36.0 vs Rattle/AnTT

Empirical side-by-side measurements of **Lean 4.36.0** (with `lean-svm`) and
**Rattle/AnTT** (with `svm-antt`) on overlapping **PerpUp Generation 2 (`g0002`)**
DeFi invariants.

Every number below was measured on the same Apple Silicon macOS host against
pinned, unmodified upstream toolchains. This comparison covers standalone
reference-model proofs in AnTT and source-definition proofs in Lean 4; it does
**not** claim equivalence between the two models, executable equivalence with
compiled sBPF binaries, or full handler-level refinement in either prover.

## Pinned toolchains

| Prover | Repository / release | Commit | Role in Generation 2 |
| --- | --- | --- | --- |
| Lean 4 | `leanprover/lean4` `v4.36.0` | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` | Source-definition proofs + compilation input |
| `lean-svm` | `aeyakovenko/lean-svm` | `be6aa017592af6034a825c413d400ad4cb792c9a` | Certified sBPF v3 lowering (`--certify`) |
| `percolator-lean` | `aeyakovenko/percolator-lean` | `32532530dbee5b96c6a50c11729ad4c57f9c7412` | Core, Matcher, Oracle Adapter |
| Rattle / AnTT | `anthropics/rattle` | `3237c1496bb7566637d2bacf51c67d8c984d4e56` | Standalone reference-model checker (`nightly-2026-08-15`) |
| `svm-antt` | `aeyakovenko/svm-antt` | `c2e6cc17554550dbc2bcf3d65459b849867623d9` | Account/transaction model for Reopen & CollectLocked |

## Measured metrics

| Metric | Lean 4.36.0 + `lean-svm` | Rattle/AnTT (`--no-cache`) |
| --- | --- | --- |
| Cold toolchain setup | Prebuilt release archive (unpack in seconds) | `9m 49s` (`cargo build --locked --release -p antt -p antt-core`) |
| Generation 2 source checked | `4,022` committed LoC (`Feed.lean` `814`, Launch `3,208`); `4,622` LoC including generated `FeedConfig`/`Accounts`/`Terms` | `588` LoC across 4 standalone G2 models (`1,467` LoC across all 9 `.antt` modules) |
| Generation 2 proofs / checks | `712` LoC (`FeedProofs.lean` `367`, `LaunchProofs.lean` `345`); `28` theorems (`16` FEED + `12` Launch) | `106` G2 declarations (`35` concrete `refl` + `31` universal theorems); `279` total declarations across 9 modules (+ generated `Lib`) |
| Elaborated dependencies | `percolator-lean`, `lean-svm`, `batteries`, `Qq`, `iris-lean` | `51` dependency modules; `1,181` admitted items whose checks used trusted native computation (normal checker kernel) |
| Dependency build time | `8.71 s` (FEED deps) + `8.58 s` (Launch deps) = `17.29 s` real | Included in `--no-cache` check below |
| Proof check time | `1.48 s` (`FeedProofs.lean`) + `1.12 s` (`LaunchProofs.lean`) = `2.60 s` real (`19.89 s` real incl. deps) | `0.66 s` median (`0.66 s`, `0.66 s`, `0.71 s` across 3 SHA-256-verified runs, all 9 modules) |
| Axioms / trust base | Standard axioms only (`propext`, `Quot.sound`; `Classical.choice` on 6 theorems; 0 axioms on 4 `decide` theorems); 0 `sorryAx` | `native-extensions: ["nat"]` (cubical SIP-transported `native.Nat`); 0 project axioms, 0 holes, 0 rejections, 0 warnings in G2 modules |
| sBPF compilation | Yes: certified sBPF v3 ELFs (`perpup_feed.so` `27,648` B, `perpup_launch.so` `134,360` B, `refinement: CERTIFIED`) | No sBPF backend |

## Theorem-by-theorem mapping (Generation 2)

Notice the domain boundary: Lean proves several arithmetic theorems directly
over **`UInt64`** definitions imported from the compiled program source (plus
`Nat` for unbounded integer properties). All four AnTT modules check standalone
reference models over **unbounded `ℕ`**. Line counts below span each theorem or
grouped theorem block inclusive of intervening blank lines between declarations.

| Invariant / component | Lean 4 (`FeedProofs.lean` / `LaunchProofs.lean`) | Rattle/AnTT (`conformance/antt/G2*.antt`) | Lines (Lean vs AnTT) | Domain & coverage notes |
| --- | --- | --- | --- | --- |
| Positioned `SettleLocked` non-dilution | `settleLocked_non_dilutive` | `G2SettlePositionedModel.settleLocked_non_dilutive` | 17 vs 20 | Both unbounded naturals (`Nat` / `ℕ`) |
| `5× IM` reserve preservation | `settleLocked_preserves_reserve` | `G2SettlePositionedModel.settleLocked_preserves_reserve` | 6 vs 6 | AnTT takes `pay ≤ availableQuote f E I`; Lean takes `pay ≤ min f (E - 5 * I)` |
| `availableQuote` specification | `availableQuote_spec` (`UInt64`) | `availableQuote_zero_of_im_exceeds`, `availableQuote_le_capital`, `availableQuote_preserves_reserve` | 27 vs 16 | Lean proves stronger `UInt64` wrap-free equality; AnTT proves 3 weaker properties over `ℕ` |
| `SettleLocked` control gates | LiteSVM covers reserve rejection (`929`) and happy settlement (`launch_tests.rs:1535-1598`) | `settleLocked_zero_locked_refused`, `settleLocked_residual_nonzero_refused` | — vs 11 | AnTT model-only gate proofs (zero-locked and nonzero-residual branches) |
| Forward-priced LP execute & cancel gates | Tested in LiteSVM | `G2ForwardPricingModel` (9 theorems: `execute_not_ready_refused`, `execute_same_slot_refused`, `execute_same_time_refused`, `cancel_resolved_always_allowed`, `cancel_early_always_refused`, `cancel_ready_blocked_before_expiry`, `cancel_breaker_blocked_before_expiry`, `cancel_non_owner_blocked_before_expiry`, `cancel_expired_permissionless`) | — vs 53 | AnTT model-only state-machine proofs |
| Two-hop WSOL interval containment | `twoHop_interval_containment` | `G2TwoHopAggregateModel.twoHop_interval_containment` | 38 vs 24 | Both unbounded naturals; AnTT uses `satSub` |
| Two-hop WSOL depth monotonicity | `twoHop_depth_monotone` | `G2TwoHopAggregateModel.twoHop_depth_monotone` | 6 vs 6 | Both unbounded naturals |
| Circuit breaker allowed bps `[500, 3500]` | `circuitAllowedBps_bounded` (`UInt64`) | `G2TwoHopAggregateModel.circuitAllowedBps_bounded` (`ℕ`) | 28 vs 5 | Lean discharges `UInt64` mul/add/min wrap obligations; AnTT is 1-line `grind_qf` |
| `pairDigest`, `ArmCircuitBreaker`, `Aggregate` gates | Tested in LiteSVM (incl. exact idempotent replay) | `pairDigest_zero_always_false`, `evalAggregate_first_round_publishes`, `evalAggregate_exact_replay_noop`, `evalArm_no_data_refused`, `evalArm_lotChanged_refused` | — vs 22 | AnTT model-only gate proofs (`isCurrentAgg` abstracts `Feed.isCurrentAggregate`) |
| Underfunded curve reset gates | Tested in LiteSVM | `G2UnderfundedResetModel` (5 theorems: `reset_nonzero_phase_refused`, `reset_before_grace_refused`, `reset_nonce_exhausted_refused`, `reset_at_or_above_threshold_refused`, `reset_underfunded_allowed`) | — vs 33 | Mirrors `Pre.lean:358-369` order incl. non-negative clock & `resetNonce < 65535` |
| Zero-dust reset refund conservation | `resetRefund_bounded` | `refundDue_final_holder_exact`, `refundDue_bounded` | 12 vs 17 | Both unbounded naturals; `Pre.lean:462` additionally rejects `shares == 0` |
| Mean & widened confidence (`UInt64`) | `minmax_toNat`, `meanOf_toNat`, `meanOf_between`, `widenedConf_covers` | — | Lean only | Depends on `UInt64` source defs |
| Rent ceiling (`1.0`, `2.0`, `1.5`) | `rentCeilPure_exact_one_two_half` (both files) | — | Lean only | IEEE-754 bit-level `UInt64` shifts/masks |
| Lot payment telescoping | `lotPayment_telescoping` | — | Lean only | `Nat` division monotonicity |
| Forward deposit cost bound | `deposit_cost_le_amount` | — | Lean only | `Nat` floor/ceil bound |
| Fee split conservation & carry | `feeSplit_conserves`, `feeSplit_carry_lt_bps`, `feeSplit_lp_le_accrued` | — | Lean only | `Nat` bps conservation |
| PDA tags, Ed25519 header & layouts | `recordTag_*`, `ed_header_fields`, `signedDepth_sum_fits`, `feedExtension_fits`, `recordLayout_fits`, `minimumPrice_markSteps`, `launchLayouts_fit`, `pdaTags_nodup` | — | Lean only | Byte offsets, `UInt32` injectivity, `Nodup` |

## Empirical engineering findings

1. **Running the real checker catches silent model bugs immediately.** All four
   initial Generation 2 `.antt` models passed regex-based structural Node tests
   yet failed the real `antt check` parser (`data Foo : Type` instead of
   `pub data Foo : Type 0 where`). Offline text checks cannot substitute for
   typechecking against the pinned kernel.
2. **Where AnTT proof scripts are shorter (and why).** For pure boolean
   decision trees and unbounded `ℕ` inequalities, AnTT's `grind_qf`,
   `omega (h1, h2, ...)` tuple hints, and SIP-univalent `native.Nat` library
   produced compact proofs (`circuitAllowedBps_bounded`: 5 lines vs 28 lines in
   Lean; `twoHop_interval_containment`: 24 lines vs 38 lines). For theorems
   already written over `Nat` in both systems, lengths were nearly identical
   (`twoHop_depth_monotone`: 6 vs 6; `settleLocked_non_dilutive`: 17 in Lean vs
   20 in AnTT).
3. **Unfolding hygiene and diagnostics.** AnTT requires explicit `unfolding`
   annotations for `unfoldable` definitions (or `abbrev` for transparent
   helpers). When an unfolding is missing, the checker reports the exact trial
   `unfolding` line that works, keeping refactors fast.
4. **Build cost vs iteration speed.** Building `antt` from source with Rust
   `nightly-2026-08-15` took `9m 49s`, so CI caches the binary keyed by
   `RATTLE_REV`. Once cached, checking all 9 modules (`279` declarations, `51`
   dependencies) with `--no-cache` takes **`0.66 s`**, faster than compiling
   the standalone Lean `FeedProofs.lean` + `LaunchProofs.lean` pair (`2.60 s`)
   and much faster than rebuilding their `.olean` dependencies (`17.29 s`).
5. **Where Lean 4 remains irreplaceable today.** Proving overflow safety over
   `UInt64`, bit-level IEEE-754 rent rounding (`rentCeilPure`), `UInt32` PDA tag
   distinctness, account layout offsets, and compiling the **exact proved
   source** to certified sBPF v3 ELFs via `lean-svm` currently have no
   equivalent in Rattle/AnTT.

## Limitations and non-claims

- The AnTT models are **standalone transcriptions** of Generation 2 logic and
  constants (`conformance/tools/g0002-antt-models.test.mjs` checks constant
  alignment with `terms.json`). There is no machine-checked refinement link
  between the `.antt` models and the Lean program sources or compiled ELFs.
- AnTT ran with its normal checker kernel, not a separate slow-kernel replay,
  and with `native-extensions: ["nat"]` enabled.
- Neither prover verifies the compiler backend, Agave runtime syscalls, or the
  trusted single price publisher.

## Reproduce

### Rattle/AnTT (all 9 modules, 279 declarations)

```sh
bash conformance/antt/check.sh
```

Set `ANTT_BIN` to a cached binary to skip the `9m 49s` source build; set
`ANTT_WORK_DIR` to reuse pinned `anthropics/rattle` and `aeyakovenko/svm-antt`
checkouts.

### Lean 4.36.0 (Generation 2 proofs)

Requires Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and a built
checkout of `percolator-lean@32532530` with `lean-svm@be6aa017`:

```sh
GEN=protocol/generations/g0002/sources
OUT="$(mktemp -d)"
bash "$GEN/feed/build-feed.sh" "$UPSTREAM" "$OUT/feed" draft
bash "$GEN/launch/build-launch.sh" "$UPSTREAM" "$OUT/launch" draft
```

Both scripts generate the config modules, compile dependencies, run every
`#print axioms` check (rejecting any non-standard axiom or `sorryAx`), and
build the certified draft ELFs.
