/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The checks of `CancelLpRequest` pass for the owner of a redemption that waits.
-/
import PerpUpG0004.RequestGoes
import PerpUpG0004.LpCancelled

set_option autoImplicit false

namespace PerpUpG0004.CancelGoes

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.LpSteps
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpRedeemSteps PerpUpG0004.MarketUse PerpUpG0004.CheckGoes PerpUpG0004.RequestGoes PerpUpG0004.LpCancelled
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpRequestSteps (IsRequest four_words)
open PerpUpG0004.LpPoolBlock (coreProgram)

/-! ### Steps that change nothing but the memory and the stack pointer -/

/-- `t` is `s` with another memory and another stack pointer. -/
def Local (s t : SvmState) : Prop := t = { s with mem := t.mem, stackSp := t.stackSp }

theorem word_local (s : SvmState) (p v : UInt64) : Local s (s.writeU64 p v) := rfl
theorem Local.refl (s : SvmState) : Local s s := rfl
theorem Local.unix {s t : SvmState} (h : Local s t) : t.unixTimestamp = s.unixTimestamp := by unfold Local at h; rw [h]
theorem Local.trans {s t u : SvmState} (a : Local s t) (b : Local t u) : Local s u := by unfold Local at *; rw [b, a]

/-- Every accepted run of `m` is such a step. -/
class Keeps {α : Type} (m : SolanaM α) : Prop where
  keeps : ∀ (s : SvmState) (a : α) (t : SvmState), m s = .ok a t → Local s t

theorem kept {α : Type} {m : SolanaM α} [i : Keeps m] {s t : SvmState} {a : α} (h : m s = .ok a t) : Local s t := i.keeps s a t h

instance keeps_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [i : Keeps m] [j : ∀ a, Keeps (f a)] : Keeps (m >>= f) := ⟨fun s a t h => by
  obtain ⟨x, u, h1, h2⟩ := bind_ok.mp h
  exact (i.keeps s x u h1).trans ((j x).keeps u a t h2)⟩
instance {α : Type} (a : α) : Keeps (pure a) := ⟨fun _ _ _ h => by rw [(pure_ok.mp h).2]; rfl⟩
instance {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [i : Keeps f] [j : Keeps g] : Keeps (if c then f else g) := by split <;> assumption
instance (c : Bool) (e : UInt64) : Keeps (SolanaM.require c e) := ⟨fun _ _ _ h => by rw [(require_ok.mp h).2]; rfl⟩
instance (p o : UInt64) : Keeps (loadU8 p o) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o : UInt64) : Keeps (loadU16 p o) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o : UInt64) : Keeps (loadU32 p o) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o : UInt64) : Keeps (loadU64 p o) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p : UInt64) : Keeps (rawLoadU8 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p : UInt64) : Keeps (rawLoadU64 p) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o : UInt64) (v : UInt8) : Keeps (storeU8 p o v) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o : UInt64) (v : UInt32) : Keeps (storeU32 p o v) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (p o v : UInt64) : Keeps (storeU64 p o v) := ⟨fun _ _ _ h => by cases h; rfl⟩
instance (n : UInt64) : Keeps (stackAlloc n) := ⟨fun _ _ _ h => by cases h; rfl⟩
theorem bytes_kept (bs : List UInt8) : ∀ (s : SvmState) (p : UInt64), Local s (s.writeBytes p bs) := by
  induction bs with
  | nil => intro s p; exact Local.refl s
  | cons b bs ih => intro s p; exact Local.trans (t := s.writeU8 p b) rfl (ih _ _)
instance (v n o : UInt64) : Keeps (sysSha256 v n o) := ⟨fun s a t h => by
  unfold sysSha256 at h
  split at h
  · cases h
  · cases h; exact bytes_kept _ _ _⟩
instance (p : UInt64) : Keeps (sysGetClock p) := ⟨fun s a t h => by
  unfold sysGetClock at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · obtain ⟨-, rfl⟩ := SvmStep.ok.inj h
      have w (y : SvmState) (q v : UInt64) : Local y (y.writeU64 q v) := rfl
      exact (((w _ _ _).trans (w _ _ _)).trans (w _ _ _)).trans (w _ _ _) |>.trans (w _ _ _)⟩

/-- Shows that the functions named consist of such steps. -/
macro "keeps" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | refine @keeps_bind _ _ _ _ ?_ (fun _ => ?_) | infer_instance | split)))

instance (p q : UInt64) : Keeps (pubkeyEq p q) := by keeps [pubkeyEq]
instance (p a b c d : UInt64) : Keeps (keyIs p a b c d) := by keeps [keyIs]
instance (a : UInt64) : Keeps (AccountView.dataLen a) := by keeps [AccountView.dataLen]
instance (a : UInt64) : Keeps (AccountView.isSigner a) := by keeps [AccountView.isSigner]
instance (a : UInt64) : Keeps (AccountView.isWritable a) := by keeps [AccountView.isWritable]
instance (a i : UInt64) : Keeps (acc a i) := by keeps [acc]
instance (a i : UInt64) : Keeps (Wrapper.keyAt a i) := by keeps [Wrapper.keyAt]
instance (a i : UInt64) : Keeps (Wrapper.dataAt a i) := by keeps [Wrapper.dataAt]
instance (a k e : UInt64) : Keeps (requireKey a k e) := by keeps [requireKey]
instance (a : UInt64) : Keeps (requireSigned a) := by keeps [requireSigned]
instance (a : UInt64) : Keeps (Wrapper.requireWritable a) := by keeps [Wrapper.requireWritable]
instance (a : UInt64) : Keeps (requireTokenProgram a) := by keeps [requireTokenProgram]
instance (a : UInt64) : Keeps (requireQuoteMint a) := by keeps [requireQuoteMint]
instance (v i p l : UInt64) : Keeps (part v i p l) := by keeps [part]
instance (s : UInt64) (tag : UInt32) (b : UInt8) (k : UInt64) : Keeps (seedStart s tag b k) := by keeps [seedStart]
instance (p n g t : UInt64) : Keeps (seedsDiff p n g t) := by keeps [seedsDiff]
instance (p n g t e : UInt64) : Keeps (requireStored p n g t e) := by keeps [requireStored]
instance (a g : UInt64) : Keeps (lpPool a g) := by keeps [lpPool]
instance (b k u : UInt64) (n : UInt32) : Keeps (requestSeeds b k u n) := by keeps [requestSeeds]
instance (r a g : UInt64) : Keeps (lpRequest r a g) := by keeps [lpRequest]
instance (a : UInt64) : Keeps (ownedByCore a) := by keeps [ownedByCore]
instance (a p : UInt64) : Keeps (marketStatus a p) := by keeps [marketStatus]
instance (a p : UInt64) : Keeps (knownMarket a p) := by keeps [knownMarket]
instance (c : UInt64) : Keeps (readClock c) := by keeps [readClock]
instance (e r : UInt64) : Keeps (roundExists e r) := by keeps [roundExists]
instance (a p r : UInt64) : Keeps (checkCancelAsset a p r) := by keeps [checkCancelAsset]
instance (a r : UInt64) (b : Bool) : Keeps (checkCancellation a r b) := by keeps [checkCancellation]
instance (a g : UInt64) : Keeps (checkCancelAccounts a g) := by keeps [checkCancelAccounts]
instance (a g : UInt64) : Keeps (cancelling a g) := by keeps [cancelling]

/-! ### What the owner of a waiting redemption brings -/

/-- The account at `m` can be read as the pool's market or as one that is gone: it is not Core's, or it is a closed market, or an
    open one of the size that Core gives markets, with a status that Core knows. -/
def MarketKnown (s : SvmState) (m : UInt64) : Prop :=
  readPubkey s (m + 40) = coreProgram → 4 ≤ s.readU64 (m + 80) ∧ (s.readU32 (m + 88) = closedMagic ∨
    s.readU32 (m + 88) = marketMagic ∧ s.readU64 (m + 80) = marketSize ∧ s.readU8 (m + 88 + Mkt.status) ≤ 2)

/-- The market is not Active any more: its account is not Core's, or is marked as closed, or says so. -/
def MarketOver (s : SvmState) (m : UInt64) : Prop :=
  readPubkey s (m + 40) ≠ coreProgram ∨ s.readU32 (m + 88) = closedMagic ∨ s.readU8 (m + 88 + Mkt.status) ≠ 0

/-- **The waiting time.** The request with data at `r` is as old as the price window, or it is as old as `LP_CANCEL_MIN_SLOTS` and
    the price account with data at `e` has no round that is later than the request. -/
def Waited (s : SvmState) (e r : UInt64) : Prop :=
  (s.readU64 (r + Req.requestSlot)).toNat + Policy.LP_PRICE_WINDOW_SLOTS.toNat ≤ s.slot.toNat ∨
    (s.readU64 (r + Req.requestSlot)).toNat + Policy.LP_CANCEL_MIN_SLOTS.toNat ≤ s.slot.toNat ∧
      priceQualifies (s.readU64 (e + Price.postedSlot)) (s.readU64 (e + Price.publishTime)) (s.readU64 (r + Req.requestSlot))
        (s.readU64 (r + Req.requestTime)) = false

/-- The pool lies at the address of its seeds. -/
def PoolPlace (s : SvmState) (pool program : UInt64) : Prop :=
  pdaDerive (seeds poolTag (readPubkey s (pool + 88 + Pool.curve)) (s.readBytes (pool + 88 + Pool.epoch) 2) ++ [s.readU8 (pool + 88 + Pool.bump)])
    (pubkeyToBytes (readPubkey s program)) = pubkeyToBytes (readPubkey s (pool + 8))

/-- The request lies at the address of its seeds. -/
def RequestPlace (s : SvmState) (request pool program : UInt64) : Prop :=
  pdaDerive (seeds requestTag (readPubkey s (pool + 8)) (pubkeyToBytes (readPubkey s (request + 88 + Req.user)) ++
      u32ToLeBytes (s.readU32 (request + 88 + Req.nonce))) ++ [s.readU8 (request + 88 + Req.bump)])
    (pubkeyToBytes (readPubkey s program)) = pubkeyToBytes (readPubkey s (request + 8))

/-- **A redemption that its owner may cancel.** The accounts are, in this order: the owner, the pool, its market, its price account,
    the request, the owner again, the pool's escrow for shares, the owner's share account, the share mint, the Token program. -/
structure Cancellable (s : SvmState) (arr program : UInt64) : Prop where
  signs : s.readU8 (role s arr 0 + 1) ≠ 0
  writes : ∀ j ∈ [(1 : UInt64), 4, 5, 6, 7], s.readU8 (role s arr j + 2) ≠ 0
  pool : IsPool s (role s arr 1) program
  place : PoolPlace s (role s arr 1) program
  market : nameOf s arr 2 = readPubkey s (role s arr 1 + 88 + Pool.market)
  feed : nameOf s arr 3 = readPubkey s (role s arr 1 + 88 + Pool.feed)
  token : nameOf s arr 9 = tokenProgram
  request : IsRequest s (role s arr 4) (role s arr 1) program
  lies : RequestPlace s (role s arr 4) (role s arr 1) program
  time : s.readU64 (role s arr 4 + 88 + Req.requestTime) < 0x8000000000000000
  pending : s.readU8 (role s arr 4 + 88 + Req.state) = 0
  redemption : s.readU8 (role s arr 4 + 88 + Req.kind) = 1
  owner : nameOf s arr 0 = readPubkey s (role s arr 4 + 88 + Req.user)
  user : nameOf s arr 5 = readPubkey s (role s arr 4 + 88 + Req.user)
  escrow : nameOf s arr 6 = readPubkey s (role s arr 1 + 88 + Pool.shareEscrow)
  mint : nameOf s arr 8 = readPubkey s (role s arr 1 + 88 + Pool.shareMint)
  known : MarketKnown s (role s arr 2)
  /-- In a market that is Active the request has waited. -/
  waited : MarketOver s (role s arr 2) ∨ Waited s (role s arr 3 + 88) (role s arr 4 + 88)
  clock : s.unixTimestamp < 0x8000000000000000

/-! ### The checks -/

/-- A market that can be read has a status, and one that is over is not reported as Active. -/
theorem known_goes {m p : UInt64} {s : SvmState} (k : MarketKnown s m) :
    ∃ v, knownMarket m p s = .ok v s ∧ (MarketOver s m → v ≠ 0) := by
  have wrap {v : UInt64} (h : marketStatus m p s = .ok v s) (n : v ≠ marketMalformed) (o : MarketOver s m → v ≠ 0) :
      ∃ v, knownMarket m p s = .ok v s ∧ (MarketOver s m → v ≠ 0) :=
    ⟨v, bind_ok.mpr ⟨v, s, h, bind_ok.mpr ⟨(), s, require_ok.mpr ⟨bne_iff_ne.mpr n, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩, o⟩
  have gone : marketGone ≠ marketMalformed ∧ marketGone ≠ 0 := by decide
  by_cases c : ¬ readPubkey s (m + 40) = coreProgram
  · refine wrap (v := marketGone) ?_ gone.1 fun _ => gone.2
    unfold marketStatus
    exact bind_ok.mpr ⟨false, s, is_ok.mpr ⟨(decide_eq_false c).symm, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩
  have c := Decidable.not_not.mp c
  obtain ⟨l4, k⟩ := k c
  have start {v : UInt64} (h : (do
      let magic ← loadU32 (AccountView.dataPtr m) 0
      if magic == closedMagic then return marketGone
      if magic != marketMagic || s.readU64 (m + 80) != marketSize then return marketMalformed
      if !(← keyIs (AccountView.dataPtr m + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) then return marketGone
      if (← loadU64 (AccountView.dataPtr m) Mkt.marketId) != (← loadU64 p Pool.marketId) then return marketGone
      let status := (← loadU8 (AccountView.dataPtr m) Mkt.status).toUInt64
      return if status > 2 then marketMalformed else status : SolanaM UInt64) s = .ok v s) : marketStatus m p s = .ok v s := by
    unfold marketStatus
    refine bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true c).symm, rfl⟩, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨_, s, len_ok.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [ite_eq_right (UInt64.not_lt.mpr l4)]
    exact h
  have magic : loadU32 (AccountView.dataPtr m) 0 s = .ok (s.readU32 (m + 88)) s := load32_ok.mpr ⟨by rw [UInt64.add_zero]; rfl, rfl⟩
  by_cases d : s.readU32 (m + 88) = closedMagic
  · refine wrap (v := marketGone) (start (bind_ok.mpr ⟨_, s, magic, ?_⟩)) gone.1 fun _ => gone.2
    rw [d]; exact pure_ok.mpr ⟨rfl, rfl⟩
  obtain ⟨m1, m2, m3⟩ := k.resolve_left d
  have rest {v : UInt64} (h : (do
      if !(← keyIs (AccountView.dataPtr m + Mkt.dex) DEX_0 DEX_1 DEX_2 DEX_3) then return marketGone
      if (← loadU64 (AccountView.dataPtr m) Mkt.marketId) != (← loadU64 p Pool.marketId) then return marketGone
      let status := (← loadU8 (AccountView.dataPtr m) Mkt.status).toUInt64
      return if status > 2 then marketMalformed else status : SolanaM UInt64) s = .ok v s) : marketStatus m p s = .ok v s := by
    refine start (bind_ok.mpr ⟨_, s, magic, ?_⟩)
    rw [m1, m2, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact h
  by_cases x : ¬ readPubkey s (m + 88 + Mkt.dex) = ⟨DEX_0, DEX_1, DEX_2, DEX_3⟩
  · refine wrap (v := marketGone) (rest (bind_ok.mpr ⟨false, s, is_ok.mpr ⟨(decide_eq_false x).symm, rfl⟩, ?_⟩)) gone.1 fun _ => gone.2
    exact pure_ok.mpr ⟨rfl, rfl⟩
  have x := Decidable.not_not.mp x
  by_cases y : ¬ s.readU64 (m + 88 + Mkt.marketId) = s.readU64 (p + Pool.marketId)
  · refine wrap (v := marketGone) (rest (bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true x).symm, rfl⟩, ?_⟩)) gone.1 fun _ => gone.2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩⟩
    rw [show AccountView.dataPtr m = m + 88 from rfl]
    rw [ite_eq_left (bne_iff_ne.mpr y)]
    exact pure_ok.mpr ⟨rfl, rfl⟩
  have y := Decidable.not_not.mp y
  have small : ¬ (s.readU8 (m + 88 + Mkt.status)).toUInt64 > 2 := by
    have a := UInt8.le_iff_toNat_le.mp m3
    intro h
    have b := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt8.toNat_toUInt64] at b
    have : (2 : UInt8).toNat = 2 := rfl
    have : (2 : UInt64).toNat = 2 := rfl
    omega
  refine wrap (v := (s.readU8 (m + 88 + Mkt.status)).toUInt64) (rest (bind_ok.mpr ⟨true, s, is_ok.mpr ⟨(decide_eq_true x).symm, rfl⟩, ?_⟩)) ?_ ?_
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, load64_ok.mpr ⟨rfl, rfl⟩, ?_⟩⟩
    rw [show AccountView.dataPtr m = m + 88 from rfl]
    rw [ite_eq_right (by simpa using y)]
    refine bind_ok.mpr ⟨_, s, load8_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨?_, rfl⟩⟩
    exact (ite_eq_right small).symm
  · intro h; exact small (by rw [h]; decide)
  · rintro (o | o | o) z
    · exact o c
    · exact d o
    · exact o (UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat z))

/-- Whoever has waited may cancel. -/
theorem code_goes {s : SvmState} {e r : UInt64} (w : Waited s e r) :
    cancelCode true (priceQualifies (s.readU64 (e + Price.postedSlot)) (s.readU64 (e + Price.publishTime)) (s.readU64 (r + Req.requestSlot))
      (s.readU64 (r + Req.requestTime))) (outage s.slot (s.readU64 (e + Price.postedSlot))) true (ageOf s.slot (s.readU64 (r + Req.requestSlot))) = 0 := by
  unfold Waited at w
  generalize priceQualifies _ _ _ _ = q at w ⊢
  generalize outage _ _ = o
  generalize s.readU64 (r + Req.requestSlot) = since at w ⊢
  have n1 : Policy.LP_PRICE_WINDOW_SLOTS.toNat = 1500 := rfl
  have n2 : Policy.LP_CANCEL_MIN_SLOTS.toNat = 286 := rfl
  have le : since ≤ s.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : ageOf s.slot since = s.slot - since := ite_eq_right (UInt64.not_lt.mpr le)
  have sub : (s.slot - since).toNat = s.slot.toNat - since.toNat := UInt64.toNat_sub_of_le _ _ le
  rw [age]
  have old : ¬ s.slot - since < Policy.LP_CANCEL_MIN_SLOTS := UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold cancelCode
  cases q
  · simp [old]
  · have w := w.resolve_right (by simp)
    have big : s.slot - since ≥ Policy.LP_PRICE_WINDOW_SLOTS := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [big]

section
variable {k : Nat} {s t : SvmState}

theorem half (u : Uses k s t) {x o : UInt64} (n : Near s x) (l : o.toNat ≤ 4096) : t.readU32 (x + o) = s.readU32 (x + o) := by
  have h1 := n.1; have h2 := n.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact readU32_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun y hy => u.mem y (by have := hy.1; omega)

theorem MarketKnown.uses {m : UInt64} (h : MarketKnown s m) (u : Uses k s t) (n : Near s m ∧ Near s (m + 88)) : MarketKnown t m := by
  unfold MarketKnown at *
  rw [u.name n.1 (by decide), u.word n.1 (by decide), half u n.1 (by decide), u.byte n.2 (by decide)]; exact h

theorem MarketOver.uses {m : UInt64} (h : MarketOver s m) (u : Uses k s t) (n : Near s m ∧ Near s (m + 88)) : MarketOver t m := by
  unfold MarketOver at *
  rw [u.name n.1 (by decide), half u n.1 (by decide), u.byte n.2 (by decide)]; exact h

theorem Waited.uses {e r : UInt64} (h : Waited s e r) (u : Uses k s t) (l : Local s t) (n : Near s e) (m : Near s r) : Waited t e r := by
  have slot : t.slot = s.slot := by rw [l]
  unfold Waited at *
  rw [u.word n (by decide), u.word n (by decide), u.word m (by decide), u.word m (by decide), slot]; exact h

theorem request_uses {x p g : UInt64} (i : IsRequest s x p g) (u : Uses k s t) (n : Near s x ∧ Near s (x + 88)) (m : Near s p)
    (q : Near s g) : IsRequest t x p g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := i
  have z := u.word (o := 0) n.2 (by decide)
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at z y
  exact ⟨by rw [u.name n.1 (by decide), y]; exact h1, by rw [u.word n.1 (by decide)]; exact h2, by rw [z]; exact h3,
    by rw [u.name n.2 (by decide), u.name m (by decide)]; exact h4, by rw [u.byte n.2 (by decide)]; exact h5,
    by rw [u.byte n.2 (by decide), u.byte n.2 (by decide)]; exact h6⟩

theorem lies_uses {x p g : UInt64} (i : RequestPlace s x p g) (u : Uses k s t) (n : Near s x ∧ Near s (x + 88)) (m : Near s p)
    (q : Near s g) : RequestPlace t x p g := by
  have y := u.name (o := 0) q (by decide)
  rw [UInt64.add_zero] at y
  unfold RequestPlace at *
  rw [u.name m (by decide), u.name n.2 (by decide), half u n.2 (by decide), u.byte n.2 (by decide), y, u.name n.1 (by decide)]
  exact i
end

/-- The clock is read. -/
theorem clock_goes {c : UInt64} {s : SvmState} (pos : 0 < c.toNat) (low : c.toNat + 40 ≤ ACC_MEM_LO.toNat) (aligned : c.toNat % 8 = 0)
    (time : s.unixTimestamp < 0x8000000000000000) : ∃ t, readClock c s = .ok () t ∧ t.readU64 c = s.slot := by
  have ne : c ≠ 0 := fun q => by rw [q] at pos; exact absurd pos (by decide)
  obtain ⟨t, run, slot, -, -, -, unix⟩ := (sysGetClock_spec c s).2 ne (by omega) aligned
  refine ⟨t, ?_, slot⟩
  unfold readClock
  exact bind_ok.mpr ⟨0, t, run, bind_ok.mpr ⟨(), t, require_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩,
    require_ok.mpr ⟨decide_eq_true (by rw [unix]; exact time), rfl⟩⟩⟩⟩

/-- **The owner may cancel** once the market is not Active any more or the request has waited. -/
theorem cancellation_goes {arr r : UInt64} {s : SvmState} (i : Input s arr 10) (known : MarketKnown s (role s arr 2))
    (waited : MarketOver s (role s arr 2) ∨ Waited s (role s arr 3 + 88) r) (nr : Near s r) (time : s.unixTimestamp < 0x8000000000000000)
    (room : 40 < s.stackSp.toNat) (aligned : s.stackSp.toNat % 8 = 0) : ∃ t, checkCancellation arr r true s = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  obtain ⟨v, run, over⟩ := known_goes (p := role s arr 1 + 88) known
  have first {t : SvmState} (h : (if v != 0 then
        SolanaM.require (cancelCode false false false true 0 == 0) (cancelCode false false false true 0)
      else do
        let clock ← stackAlloc 40
        readClock clock
        let e ← dataAt arr 3
        let slot ← loadU64 clock 0
        let age := ageOf slot (← loadU64 r Req.requestSlot)
        let code := cancelCode true (← roundExists e r) (outage slot (← loadU64 e Price.postedSlot)) true age
        SolanaM.require (code == 0) code : SolanaM Unit) s = .ok () t) : checkCancellation arr r true s = .ok () t := by
    unfold checkCancellation
    exact bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, s, bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩,
      bind_ok.mpr ⟨v, s, run, h⟩⟩⟩
  by_cases z : v ≠ 0
  · exact ⟨s, first (by rw [ite_eq_left (bne_iff_ne.mpr z)]; exact require_ok.mpr ⟨by decide, rfl⟩)⟩
  have z := Decidable.not_not.mp z
  subst z
  have w := waited.resolve_left fun o => over o rfl
  obtain ⟨b, s0, al⟩ : ∃ b s0, stackAlloc 40 s = .ok b s0 := ⟨_, _, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n : (40 : UInt64).toNat = 40 := rfl
  have unix : s0.unixTimestamp = s.unixTimestamp := by cases al; rfl
  have slot0 : s0.slot = s.slot := by cases al; rfl
  obtain ⟨t, ck, slot⟩ := clock_goes (c := b) (s := s0) (by omega) (by omega) (by omega) (by rw [unix]; exact time)
  have ck' := ck
  unfold readClock at ck'
  obtain ⟨_, _, c1, c2⟩ := bind_ok.mp ck'
  obtain ⟨_, _, c3, c4⟩ := bind_ok.mp c2
  obtain rfl := (reads c3).symm
  rw [← reads c4] at c1
  have u := us.wrote (clock_wrote c1 (by omega)) (by omega)
  have same : Local s t := (kept al).trans (kept ck)
  have ne : Near s (role s arr 3 + 88) := (near (s := s) (i.acc 3 (by decide)) (by omega)).2
  have w' := w.uses u same ne nr
  have go := code_goes w'
  have slot_ : t.readU64 (b + 0) = t.slot := by rw [UInt64.add_zero, slot, slot0, same]
  have round : roundExists (role s arr 3 + 88) r t = .ok (priceQualifies (t.readU64 (role s arr 3 + 88 + Price.postedSlot))
      (t.readU64 (role s arr 3 + 88 + Price.publishTime)) (t.readU64 (r + Req.requestSlot)) (t.readU64 (r + Req.requestTime))) t := by
    unfold roundExists
    exact bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩,
      bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩⟩
  refine ⟨t, first ?_⟩
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine bind_ok.mpr ⟨b, s0, al, bind_ok.mpr ⟨(), t, ck, bind_ok.mpr ⟨role s arr 3 + 88, t, bind_ok.mpr ⟨_, t, acc_ok.mpr ⟨rfl, rfl⟩,
    pure_ok.mpr ⟨by rw [i.same u.ran 3 (by decide)]; rfl, rfl⟩⟩, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, round, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨_, t, load64_ok.mpr ⟨rfl, rfl⟩, require_ok.mpr ⟨?_, rfl⟩⟩
  rw [slot_, go]; rfl

section
variable {arr program : UInt64} {s : SvmState}

/-- The accounts and the pool. -/
theorem accounts_go (c : Cancellable s arr program) (i : Input s arr 10) (room : 184 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat + 32 ≤ 2 ^ 64) :
    ∃ t, checkCancelAccounts arr program s = .ok (role s arr 1 + 88) t ∧ Uses 184 s t ∧ t.stackSp.toNat % 8 = 0 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have in' (k : UInt64) (l : k.toNat < 10) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) (by omega)
  obtain ⟨t, run, u, flat⟩ := pool_goes c.pool (i.acc 1 (by decide)) room top aligned ng c.place
  have w (j : UInt64) (m : j ∈ [(1 : UInt64), 4, 5, 6, 7]) := writes_go (c.writes j m)
  have at_ (j : UInt64) (l : j.toNat < 10) : acc arr j t = .ok (role s arr j) t := acc_ok.mpr ⟨(i.same u.ran j l).symm, rfl⟩
  refine ⟨t, ?_, u, flat⟩
  unfold checkCancelAccounts
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, signed_ok.mpr ⟨c.signs, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, w 1 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, w 4 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, w 5 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, w 6 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), s, w 7 (by decide), ?_⟩⟩
  refine bind_ok.mpr ⟨_, s, acc_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨_, t, run, ?_⟩⟩
  refine bind_ok.mpr ⟨_, t, at_ 2 (by decide), bind_ok.mpr ⟨(), t, key_ok.mpr ⟨?_, rfl⟩, ?_⟩⟩
  · rw [u.name (in' 2 (by decide)).1 (by decide), u.name (in' 1 (by decide)).2 (by decide)]; exact c.market
  refine bind_ok.mpr ⟨_, t, at_ 3 (by decide), bind_ok.mpr ⟨(), t, key_ok.mpr ⟨?_, rfl⟩, ?_⟩⟩
  · rw [u.name (in' 3 (by decide)).1 (by decide), u.name (in' 1 (by decide)).2 (by decide)]; exact c.feed
  refine bind_ok.mpr ⟨_, t, at_ 9 (by decide), bind_ok.mpr ⟨(), t, token_ok.mpr ⟨?_, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
  rw [u.name (in' 9 (by decide)).1 (by decide)]; exact c.token

/-- **The checks pass**, and they change nothing but new stack. -/
theorem cancelling_goes (c : Cancellable s arr program) (i : Input s arr 10) (room : 4096 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0) (ng : s.stackSp.toNat ≤ program.toNat ∧ program.toNat < 2 ^ 63) :
    ∃ way e, cancelling arr program s = .ok (way, role s arr 4 + 88, true) e ∧ Checked s e arr program way ∧ Local s e := by
  suffices h : ∃ way e, cancelling arr program s = .ok (way, role s arr 4 + 88, true) e by
    obtain ⟨way, e, run⟩ := h
    exact ⟨way, e, run, (cancel_opened run i ng room).2, kept run⟩
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (l : k.toNat < 10) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) (by omega)
  obtain ⟨z1, ac, u1, a1⟩ := accounts_go c i (by omega) top aligned ⟨ng.1, by omega⟩
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨z2, rq, u2, a2⟩ := request_goes (request_uses c.request u1 (in' 4 (by decide)) (in' 1 (by decide)).1 ng) (i.acc 4 (by decide)) (i.acc 1 (by decide))
    (by rw [u1.word (in' 4 (by decide)).2 (by decide)]; exact c.time) (by omega) (by omega) a1 (by omega)
    (lies_uses c.lies u1 (in' 4 (by decide)) (in' 1 (by decide)).1 ng)
  have u := u1.trans u2
  have q2 := u.room; have q2' := u.low
  have at1 (j : UInt64) (l : j.toNat < 10) : acc arr j z1 = .ok (role s arr j) z1 := acc_ok.mpr ⟨(i.same u1.ran j l).symm, rfl⟩
  have at2 (j : UInt64) (l : j.toNat < 10) : acc arr j z2 = .ok (role s arr j) z2 := acc_ok.mpr ⟨(i.same u.ran j l).symm, rfl⟩
  have n4 := (in' 4 (by decide)).2; have n1 := (in' 1 (by decide)).2
  obtain ⟨way, z3, al⟩ : ∃ way z3, stackAlloc Way.block z2 = .ok way z3 := ⟨_, _, rfl⟩
  have n32 : Way.block.toNat = 32 := rfl
  obtain ⟨ew, sw, us⟩ := alloc_ok al (by decide) (by omega)
  have u3 := u.trans us
  have rc (j : UInt64) (l : j.toNat < 10) : z3.readU64 (arr + 8 * j) = role s arr j := i.same u3.ran j l
  have slot (y : SvmState) (o v j : UInt64) (l : o.toNat ≤ 24) (l' : j.toNat < 10) :
      (y.writeU64 (way + o) v).readU64 (arr + 8 * j) = y.readU64 (arr + 8 * j) := by
    have e1 : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e1]
    have e3 : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact (wrote64 y (by omega)).r64 (by omega) (by omega)
  obtain ⟨wr, -⟩ := four_words (s := z3) (way := way) (a := role s arr 9) (b := role s arr 1) (c := role s arr 5) (d := role s arr 4) (by omega)
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  obtain ⟨z4, e4⟩ : ∃ z, z = (((z3.writeU64 (way + Way.token) (role s arr 9)).writeU64 (way + Way.pool) (role s arr 1)).writeU64 (way + Way.owner)
    (role s arr 5)).writeU64 (way + Way.request) (role s arr 4) := ⟨_, rfl⟩
  have wr4 : Wrote way.toNat 32 z3 z4 := by rw [e4, e0]; exact wr
  have u4 : Uses (184 + 232 + Way.block.toNat) s z4 := u3.wrote (a := way.toNat) (n := 32) wr4 (by omega)
  have l3 : Local z3 z4 := by
    rw [e4]
    exact (((word_local _ _ _).trans (word_local _ _ _)).trans (word_local _ _ _)).trans (word_local _ _ _)
  have l4 : Local s z4 := ((kept ac).trans (kept rq)).trans ((kept al).trans l3)
  have q4 := u4.room; have q4' := u4.low
  have at4 (j : UInt64) (l : j.toNat < 10) : role z4 arr j = role s arr j := i.same u4.ran j l
  have flat : z4.stackSp = way := wr4.sp.trans sw
  have i4 : Input z4 arr 10 := by
    refine ⟨by omega, h2, fun j l => ?_, fun j j' l l' => ?_⟩
    · have := i.acc j l; rw [show z4.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) from at4 j l]; exact this
    · rw [show z4.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) from at4 j l, show z4.readU64 (arr + 8 * j') = s.readU64 (arr + 8 * j') from at4 j' l']
      exact i.apart j j' l l'
  obtain ⟨e, go⟩ := cancellation_goes (r := role s arr 4 + 88) i4 (by rw [at4 2 (by decide)]; exact c.known.uses u4 (in' 2 (by decide)))
    (by rw [at4 2 (by decide), at4 3 (by decide)]; exact c.waited.imp (·.uses u4 (in' 2 (by decide))) (·.uses u4 l4 (in' 3 (by decide)).2 n4))
    ⟨Nat.le_trans u4.low n4.1, n4.2⟩ (by rw [l4.unix]; exact c.clock) (by omega) (by rw [flat]; omega)
  refine ⟨way, e, ?_⟩
  unfold cancelling
  refine bind_ok.mpr ⟨_, z1, ac, bind_ok.mpr ⟨_, z1, at1 1 (by decide), bind_ok.mpr ⟨_, z1, at1 4 (by decide), bind_ok.mpr ⟨_, z2, rq, ?_⟩⟩⟩⟩
  refine bind_ok.mpr ⟨_, z2, load8_ok.mpr ⟨rfl, rfl⟩, bind_ok.mpr ⟨(), z2, require_ok.mpr ⟨by rw [u.byte n4 (by decide), c.pending]; rfl, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨_, z2, at2 5 (by decide), bind_ok.mpr ⟨(), z2, key_ok.mpr ⟨by
    rw [u.name (in' 5 (by decide)).1 (by decide), u.name n4 (by decide)]; exact c.user, rfl⟩, ?_⟩⟩
  refine bind_ok.mpr ⟨(), z2, ?_, ?_⟩
  · unfold checkCancelAsset
    refine bind_ok.mpr ⟨_, z2, load8_ok.mpr ⟨rfl, rfl⟩, ?_⟩
    rw [u.byte n4 (by decide), c.redemption, ite_eq_right (by decide)]
    refine bind_ok.mpr ⟨_, z2, at2 6 (by decide), bind_ok.mpr ⟨(), z2, key_ok.mpr ⟨by
      rw [u.name (in' 6 (by decide)).1 (by decide), u.name n1 (by decide)]; exact c.escrow, rfl⟩, ?_⟩⟩
    exact bind_ok.mpr ⟨_, z2, at2 8 (by decide), key_ok.mpr ⟨by
      rw [u.name (in' 8 (by decide)).1 (by decide), u.name n1 (by decide)]; exact c.mint, rfl⟩⟩
  refine bind_ok.mpr ⟨way, z3, al, bind_ok.mpr ⟨_, z3, acc_ok.mpr ⟨(rc 9 (by decide)).symm, rfl⟩, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, ?_⟩⟩⟩
  refine bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, bind_ok.mpr ⟨role s arr 5, _, acc_ok.mpr ⟨?_, rfl⟩, bind_ok.mpr ⟨(), _, store64_ok.mpr rfl, ?_⟩⟩⟩
  · rw [slot _ _ _ 5 (by decide) (by decide), slot _ _ _ 5 (by decide) (by decide), rc 5 (by decide)]
  refine bind_ok.mpr ⟨(), z4, store64_ok.mpr e4, ?_⟩
  refine bind_ok.mpr ⟨role s arr 0 + 8, z4, bind_ok.mpr ⟨_, z4, acc_ok.mpr ⟨(at4 0 (by decide)).symm, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩, ?_⟩
  refine bind_ok.mpr ⟨true, z4, (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true ?_).symm, rfl⟩, bind_ok.mpr ⟨(), e, go, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
  rw [u4.name (in' 0 (by decide)).1 (by decide), u4.name n4 (by decide)]; exact c.owner
end

end PerpUpG0004.CancelGoes
