/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The history of a pool: any number of steps, in any order, each an accepted run of a proved instruction, or something that
  other programs do. After any of them the recorded unpaid amount is covered by the balance of the release escrow, and it is at
  least what the lots of settled epochs can still collect.

  What the runtime and the called programs guarantee is written into the steps, one field each, with its source. Nothing is
  assumed about the books of the pool. That only a settlement and a collection write to the release escrow is derived from the
  keys and authorities that the programs check (`LpKeys`), from the escrow's own authority (`Till`), and from the premise that
  neither the pool nor its escrow signs (`Mute`). For three accounts of `Graduate` it is assumed (`Founding.apart`).

  Three instructions move the ledger: the settlement, the collection and the execution of a redemption. Nine pass it by, which
  is proved too: `SettleFees`, `ClaimFees`, `CollectLpRequest`, `CancelLpRequest`, `RedeemResolved`, `RecoverOrphan`,
  `RequestDeposit`, `RequestRedeem` and the execution of a request to deposit. So do `Graduate`, which creates another pool,
  `ReserveMarket`, which creates a market for any curve, `Identity`, which has no account, and `AssertPortfolio`, which only
  reads. The settlement, the collection, the redemption and the nine on another pool leave the pool's record, its lots and epoch
  records and its release escrow alone (`another_quiet`), if the other pool's record names neither the pool nor that escrow
  (`Elsewhere`).

  The history of a pool begins behind its own `Graduate`, with the state that the Verifier accepts (`Graduated`, `Fresh`). That
  `Graduate` is no step of it: a `Graduate` in the history finds the pool there and creates another one.

  The steps are defined in LpHistorySteps.lean. LpHistoryMoves.lean has the three that move the ledger, LpHistoryQuiet.lean those
  that do not. This file has the beginning and what holds after any history.
-/
import PerpUpG0004.LpHistoryQuiet

set_option autoImplicit false

namespace PerpUpG0004.LpHistory

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpAddress (Place)
open PerpUpG0004.LpLedger (Ledger Inv Reach Move)
open PerpUpG0004.LpBank
open PerpUpG0004.CallRules (KeyApart)

/-! ### The beginning -/

/-- A pool that has settled nothing: no share is locked, the epoch is zero, nothing is unpaid, its release escrow has
    Token ownership and length and the pool as authority (`Till`), and there is no lot of it that holds shares and no record of an
    epoch of it. -/
structure Fresh (W P E : Pubkey) (B : Bank) : Prop where
  pool : PoolOf W E (B P)
  locked : (B P).word Pool.lockedShares = 0
  epoch : (B P).word Pool.lockEpoch = 0
  unpaid : (B P).word Pool.settledUnpaid = 0
  till : Till P (B E)
  lots : ∀ k, ¬ Live W P (B k)
  records : ∀ n k, Place W P n k → ¬ Record W n (B k)

/-- What the Verifier has accepted of a new pool, by the four checks of its graduation that say something of the shares. `a`, `b`,
    `c` and `d` are the states in which they ran, one after the other in one instruction; each shows the pool, account 2, or the
    release escrow, account 12, as it is stored. `none` and `blank` are not checked by the Verifier. The Wrapper writes a lot or a
    record only for a pool that exists, and there was none before, so there is no lot that names this one. That is read off the
    program. A record names no pool, so for `blank` this is not enough: a record of an older pool could stand at an address of the
    new one. That it does not is assumed as in `Another.settled`: the seeds of the two addresses differ in the key of the pool, so
    they are one address only if two derived addresses coincide. -/
structure Graduated (W P E : Pubkey) (B : Bank) (a b c d : SvmState) (arr data wrapper mint authority errors : UInt64) : Prop where
  record : ∃ t, Verifier.poolRecord (role a arr 2) wrapper a = .ok (role a arr 2 + 88) t
  id : readPubkey a wrapper = W
  shown : image a (role a arr 2) = B P
  keys : ∃ u t, Verifier.checkPoolKeys arr (role b arr 2 + 88) data b = .ok u t
  names : image b (role b arr 2) = B P ∧ nameOf b arr 12 = E
  /-- The release escrow, account 12, is none of the other accounts of the pool: market, portfolio, deposit escrow, share escrow and
      fee escrow. The Verifier refuses a list in which an account is repeated (`collect`), before these checks. -/
  apart : KeyApart b arr 12 [5, 6, 10, 11, 13]
  /-- Nor is it the share mint that the Curve names. The Verifier does not compare the two. The Curve creates the mint, and the
      release escrow is an address of the Wrapper. -/
  shares : readPubkey b (data + Verifier.Dat.shareMint) ≠ E
  zeros : ∃ u t, Verifier.checkPoolZeros (role c arr 2 + 88) c = .ok u t
  still : image c (role c arr 2) = B P
  escrow : ∃ u t, Verifier.checkEscrow (role d arr 12) mint authority errors d = .ok u t
  till : image d (role d arr 12) = B E
  /-- The authority that the check asks for is the key of the pool. -/
  owner : readPubkey d authority = P
  none : ∀ k, ¬ Live W P (B k)
  blank : ∀ n k, Place W P n k → ¬ Record W n (B k)

/-- **A graduated pool is a fresh one.** -/
theorem graduated_fresh {W P E : Pubkey} {B : Bank} {a b c d : SvmState} {arr data wrapper mint authority errors : UInt64}
    (h : Graduated W P E B a b c d arr data wrapper mint authority errors) : Fresh W P E B := by
  obtain ⟨_, r⟩ := h.record
  obtain ⟨_, _, k⟩ := h.keys
  obtain ⟨_, _, z⟩ := h.zeros
  obtain ⟨_, _, e⟩ := h.escrow
  obtain ⟨-, own, size, mark⟩ := LpStart.record_ok r
  obtain ⟨z1, z2, z3⟩ := LpStart.zeros_ok z
  obtain ⟨e1, e2, e3, -⟩ := LpStart.escrow_ok e
  obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := LpStart.keys_ok k
  have at_ {x : SvmState} (i : image x (role x arr 2) = B P) : x.readU64 (role x arr 2 + 80) = poolSize := by
    have q := (congrArg Stored.size (i.trans h.shown.symm)).trans size
    exact q
  have name : (B P).name Pool.releaseEscrow = E := by
    rw [← h.names.1, image_name (at_ h.names.1) (by decide) (by decide)]
    exact k0.trans h.names.2
  have others : ∀ o ∈ recorded, (B P).name o ≠ E := fun o m => by
    have low := recorded_low m
    have z : poolSize.toNat = 640 := rfl
    rw [← h.names.1, image_name (at_ h.names.1) (by omega) (by omega)]
    have a (i : UInt64) (m : i ∈ [(5 : UInt64), 6, 10, 11, 13]) : nameOf b arr i ≠ E := fun q =>
      h.apart i m (h.names.2.trans q.symm)
    simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [k1]; exact h.shares
    · rw [k2]; exact a 5 (by simp)
    · rw [k3]; exact a 6 (by simp)
    · rw [k4]; exact a 13 (by simp)
    · rw [k5]; exact a 10 (by simp)
    · rw [k6]; exact a 11 (by simp)
  have word {o : UInt64} (l : o.toNat + 8 ≤ 640) : (B P).word o = c.readU64 (role c arr 2 + 88 + o) := by
    rw [← h.still]; exact image_word (at_ h.still) l (by omega)
  refine ⟨⟨?_, ?_, ?_, name, others⟩, (word (by decide)).trans z1, (word (by decide)).trans z2, (word (by decide)).trans z3,
    ?_, h.none, h.blank⟩
  · rw [← h.shown]; exact own.trans h.id
  · rw [← h.shown]; exact size
  · rw [← h.shown]; exact (image_mark size (by decide)).trans mark
  · rw [← h.till]; exact ⟨e1, e2, (image_name e2 (by decide) (by decide)).trans (e3.trans h.owner)⟩

/-- A fresh pool follows the empty ledger. -/
theorem fresh_follows {W P E : Pubkey} {B : Bank} (h : Fresh W P E B) : Follows W P E B Ledger.empty where
  pool := h.pool
  locked := by rw [h.locked]; rfl
  epoch := by rw [h.epoch]; rfl
  unpaid := by rw [h.unpaid]; rfl
  record := fun n l => absurd l (Nat.not_lt_zero _)
  future := fun n k _ p => h.records n k p
  listed := fun k l => absurd l (h.lots k)
  held := fun e m => absurd m List.not_mem_nil
  till := h.till
  covered := Nat.zero_le _

/-! ### After any history -/

section
variable {W P E : Pubkey} {A B C : Bank}

theorem step_follows {L : Ledger} (ne : W ≠ tokenProgram) (far : Distinct P E) (v : Inv L)
    (f : Follows W P E B L)
    (h : Step W P E B C) : ∃ M, Move L M ∧ Follows W P E C M := by
  cases h with
  | foreign x => exact ⟨L, .same L, quiet_follows f (foreign_quiet f.pool x)⟩
  | settled x => exact settling_follows ne f x
  | collected x => exact collecting_follows ne v f x
  | redeemed x => exact redeeming_follows ne far f x
  | passed x => exact ⟨L, .same L, quiet_follows f (passing_quiet ne far f.pool f.till x)⟩
  | founded x => exact ⟨L, .same L, quiet_follows f (founding_quiet far f.pool f.till x)⟩
  | answered x => exact ⟨L, .same L, by rw [answering_same x]; exact f⟩
  | asserted x => exact ⟨L, .same L, by rw [asserting_same x]; exact f⟩
  | another x => exact ⟨L, .same L, quiet_follows f (another_quiet ne far f.pool f.till x)⟩

/-- **After any history of a fresh pool its accounts follow a ledger** that the model reaches from the empty one. -/
theorem history_follows (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B) :
    ∃ L, Reach Ledger.empty L ∧ Follows W P E B L := by
  induction h with
  | refl => exact ⟨_, .refl _, fresh_follows start⟩
  | step _ x ih =>
    obtain ⟨L, r, f⟩ := ih
    obtain ⟨M, m, g⟩ := step_follows ne far (LpLedger.inv_reach LpLedger.inv_empty r) f x
    exact ⟨M, .step r m, g⟩

/-- **The holders are covered.** After any history of a fresh pool, the balance of its release escrow is at least the recorded
    unpaid amount, and that is at least what any lots of settled epochs, each counted once, can still collect together. Both are
    inequalities: `ks` may leave lots out, and anyone may pay into the escrow. -/
theorem history_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    (ks : List (Pubkey × Pubkey)) (apart : (ks.map Prod.fst).Nodup) (each : ∀ x ∈ ks, Settled W P B x.1 x.2) :
    (ks.map fun x => partOf (B x.1) (B x.2)).sum ≤ ((B P).word Pool.settledUnpaid).toNat ∧
      ((B P).word Pool.settledUnpaid).toNat ≤ (amount (B E)).toNat := by
  obtain ⟨L, r, f⟩ := history_follows ne far start h
  exact f.lots (LpLedger.inv_reach LpLedger.inv_empty r) ks apart each

/-- **Every lot of a settled epoch has its record**, at the address of that epoch, and the balance of the release escrow is at
    least the part that the record gives it. -/
theorem lot_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {k : Pubkey} (lot : Live W P (B k)) (past : (B k).word Lot.epoch < (B P).word Pool.lockEpoch) :
    ∃ r, Settled W P B k r ∧ partOf (B k) (B r) ≤ (amount (B E)).toNat := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  obtain ⟨r, p, x, -⟩ := f.record ((B k).word Lot.epoch) (by rw [← f.epoch]; exact UInt64.lt_iff_toNat_lt.mp past)
  have s : Settled W P B k r := ⟨lot, p, x⟩
  have c := history_covered ne far start h [(k, r)] (by simp) (by simpa using s)
  exact ⟨r, s, Nat.le_trans (by simpa using c.1) c.2⟩

/-- **The premise of the instructions is met**: whenever a state after such a history holds images of the pool, at `x`, and of its
    release escrow, at `y`, that match the stored accounts, the recorded unpaid amount is covered by the escrow's balance. A
    redemption is not given the release escrow, so its account list alone does not establish this. This is the premise `Covered` of
    `collect_keeps_covered`, `settling_keeps_covered` and `settled_covered`. -/
theorem entry_covered (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {s : SvmState} {x y : UInt64} (pool : image s x = B P) (escrow : image s y = B E) : Covered s x y := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  exact covered_at f pool escrow

/-- **A collection after any history pays the lot's part.** That the run holds the images of the pool and of the release escrow
    as they are stored is part of `Collecting`. The release escrow falls by exactly that, as natural numbers, and it
    covers what is unpaid afterwards. -/
theorem collection_paid (ne : W ≠ tokenProgram) (far : Distinct P E) (start : Fresh W P E A)
    (h : History W P E A B)
    {room : UInt64 → Nat} {s t : SvmState} {arr program : UInt64} (c : Collecting W P B C room s t arr program) :
    (held t (role s arr 4)).toNat + partOf (B (nameOf s arr 2)) (B (nameOf s arr 3)) = (held s (role s arr 4)).toNat ∧
      Covered t (role s arr 1) (role s arr 4) := by
  obtain ⟨L, -, f⟩ := history_follows ne far start h
  obtain ⟨atP, -, atE, keys, two, part⟩ := collecting_base ne f c
  rw [part]
  exact (LpCollected.collect_keeps_covered c.input c.own c.stack c.run c.spaced c.lens keys two).2 (covered_at f atP atE)

end

end PerpUpG0004.LpHistory
