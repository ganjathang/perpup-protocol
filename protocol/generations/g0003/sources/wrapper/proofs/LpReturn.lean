/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A request that ends without a price: its asset goes back whole. CancelLpRequest and the returning branch of
  ExecuteLpRequest share the function `giveAssetBack`. Every theorem is about the function that the program calls.
-/
import PerpUpG0003.LpLots

namespace PerpUpG0003.LpReturn

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.LpHandlers PerpUpG0003.LpLots PerpUpG0003.Wrapper

instance (a i : UInt64) : Reads (acc a i) := by only_reads [acc]
instance (a i : UInt64) : Reads (keyAt a i) := by only_reads [keyAt]
instance (a i : UInt64) : Reads (dataAt a i) := by only_reads [dataAt]
instance (p a b c d : UInt64) : Reads (keyIs p a b c d) := by only_reads [keyIs]
instance (a : UInt64) : Reads (ownedByCore a) := by only_reads [ownedByCore]
instance (a : UInt64) : Reads (marketStatus a) := by only_reads [marketStatus]
instance (a : UInt64) : Reads (knownMarket a) := by only_reads [knownMarket]
instance (a b c : UInt64) : Reads (feedRecord a b c) := by only_reads [feedRecord]
instance (r : UInt64) : Reads (hasLot r) := by only_reads [hasLot]
instance (a b c : UInt64) : Reads (roundExists a b c) := by only_reads [roundExists]
instance (a b : UInt64) : Reads (publicationInterrupted a b) := by only_reads [publicationInterrupted]
instance (a b : UInt64) : Reads (limitIsArmed a b) := by only_reads [limitIsArmed]

instance (a i : UInt64) : Silent (keyAt a i) := by silent [keyAt]
instance (a i : UInt64) : Silent (dataAt a i) := by silent [dataAt]
instance (a : UInt64) : Silent (ownedByCore a) := by silent [ownedByCore]
instance (a : UInt64) : Silent (marketStatus a) := by silent [marketStatus]
instance (a : UInt64) : Silent (knownMarket a) := by silent [knownMarket]
instance (a : UInt64) : Silent (readClock a) := by silent [readClock]
instance (a b c : UInt64) : Silent (feedRecord a b c) := by silent [feedRecord]
instance (a b c : UInt64) : Silent (roundExists a b c) := by silent [roundExists]
instance (a b : UInt64) : Silent (publicationInterrupted a b) := by silent [publicationInterrupted]
instance (a b : UInt64) : Silent (limitIsArmed a b) := by silent [limitIsArmed]
instance (a b : UInt64) (c : Bool) : Silent (checkCancellation a b c) := by silent [checkCancellation]
instance (a b c : UInt64) : Silent (checkCancelAsset a b c) := by silent [checkCancelAsset]
instance (a b c : UInt64) : Silent (checkCancelAccounts a b c) := by silent [checkCancelAccounts]
instance (r : UInt64) : Silent (hasLot r) := by silent [hasLot]
instance (a b c d : UInt64) : Silent (reservedLot a b c d) := by silent [reservedLot]
instance (w d m a : UInt64) : Silent (owedTo w d m a) := by silent [owedTo]
instance (w a b : UInt64) : Silent (recordEnd w a b) := by silent [recordEnd]
instance (w : UInt64) : Silent (closeEnded w) := by silent [closeEnded]

/-! ### Who takes part in the end of a request -/

def Apart (x y : UInt64) : Prop := x = y ∨ x.toNat + extent ≤ y.toNat ∨ y.toNat + extent ≤ x.toNat

/-- The five words at `way` name these accounts. -/
structure Party (s : SvmState) (way token pool owner request lot : UInt64) : Prop where
  low : s.stackSp.toNat ≤ way.toNat
  high : way.toNat + 40 ≤ ACC_MEM_LO.toNat
  words : s.readU64 (way + Way.token) = token ∧ s.readU64 (way + Way.pool) = pool ∧ s.readU64 (way + Way.owner) = owner ∧ s.readU64 (way + Way.request) = request ∧
    s.readU64 (way + Way.lot) = lot
  accounts : Account pool ∧ Account owner ∧ Account request ∧ Account lot
  apart : Apart lot request ∧ Apart request owner ∧ Apart lot owner

theorem Party.keep {k : Nat} {s t : SvmState} {w a b c d e : UInt64} (p : Party s w a b c d e) (r : Ran k s t) : Party t w a b c d e := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := p.low; have h2 := p.high
  have at' (o : UInt64) (l : o.toNat + 8 ≤ 40) : t.readU64 (w + o) = s.readU64 (w + o) := by
    have e : (w + o).toNat = w.toNat + o.toNat := plus (by omega)
    exact r.r64 (by omega) (by omega)
  obtain ⟨w1, w2, w3, w4, w5⟩ := p.words
  exact ⟨Nat.le_trans r.low h1, h2, ⟨(at' _ (by decide)).trans w1, (at' _ (by decide)).trans w2, (at' _ (by decide)).trans w3, (at' _ (by decide)).trans w4,
    (at' _ (by decide)).trans w5⟩, p.accounts, p.apart⟩

/-- The request cannot be executed, returned or cancelled again: it is gone, or no longer pending. -/
def Spent (t : SvmState) (request : UInt64) : Prop := t.readU64 (request + 80) = 0 ∨ (t.readU8 (request + 88 + Req.state)).toUInt64 ≠ statePending

/-- What is owed on the request, which its user collects at any time later. -/
def Owes (t : SvmState) (request quote shares : UInt64) : Prop :=
  t.readU8 (request + 88 + Req.state) = stateCollectible.toUInt8 ∧ t.readU64 (request + 88 + Req.owedQuote) = quote ∧ t.readU64 (request + 88 + Req.owedShares) = shares

/-- Whether `dest` can take the asset: a token account of the mint `m` that the key `o` controls, not frozen. -/
theorem usable_iff {a mint owner : UInt64} {r : Bool} {s t : SvmState} (h : usable a mint owner s = .ok r t) :
    r = true ↔ Holds s a (readPubkey s (mint + 8)) (readPubkey s owner) := by
  constructor
  · exact (usable_ok h).2
  · intro ⟨h1, h2, h3, h4, h5⟩
    have k : tokensOf a mint owner s = .ok true s := by
      have k1 : holdsMint a mint s = .ok true s := by
        unfold holdsMint
        rw [bind_err (is_ok.mpr ⟨rfl, rfl⟩)]
        simp only [show readPubkey s (AccountView.ownerPtr a) = _ from h1, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [bind_err (len_ok.mpr ⟨rfl, rfl⟩), h2]
        exact (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h3).symm, rfl⟩
      unfold tokensOf
      rw [bind_err k1]
      have k2 : initialised a s = .ok true s := by
        unfold initialised
        rw [bind_err load8]
        rw [show s.readU8 (AccountView.dataPtr a + Tok.state) = 1 from h5]; rfl
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [bind_err k2]
      exact (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h4).symm, rfl⟩
    unfold usable at h
    rw [bind_err k] at h
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    rw [bind_err load8, show s.readU8 (AccountView.dataPtr a + Tok.state) = 1 from h5] at h
    exact (pure_ok.mp h).1

open Classical in
/-- What a destination receives of `amount`: all of it, or nothing if it is not a usable token account of `owner` for `mint`. -/
noncomputable def paid (s : SvmState) (dest : UInt64) (mint owner : Pubkey) (amount : UInt64) : UInt64 := if Holds s dest mint owner then amount else 0

theorem paid_holds {s : SvmState} {dest amount : UInt64} {m o : Pubkey} (h : paid s dest m o amount ≠ 0) : Holds s dest m o := by
  unfold paid at h; split at h
  · assumption
  · exact absurd rfl h

theorem paid_or {s : SvmState} {dest amount : UInt64} {m o : Pubkey} : paid s dest m o amount = amount ∨ paid s dest m o amount = 0 := by
  unfold paid; split
  · exact .inl rfl
  · exact .inr rfl

theorem owed_ok {way dest mint amount token pool owner request lot v : UInt64} {s t : SvmState} (h : owedTo way dest mint amount s = .ok v t)
    (p : Party s way token pool owner request lot) :
    t = s ∧ v = amount - paid s dest (readPubkey s (mint + 8)) (readPubkey s (owner + 8)) amount := by
  unfold owedTo at h
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    rw [eq_of_beq z]; unfold paid
    exact ⟨rfl, by split <;> rfl⟩
  · obtain ⟨_, _, a, h1⟩ := bind_ok.mp h
    obtain ⟨rfl, e1⟩ := load64_ok.mp a
    rw [e1, p.words.2.2.1] at h1
    obtain ⟨b, _, c, h2⟩ := bind_ok.mp h1
    rw [(usable_ok c).1] at h2
    have k : b = true ↔ Holds s dest (readPubkey s (mint + 8)) (readPubkey s (owner + 8)) := usable_iff c
    unfold paid
    split at h2
    · rename_i y
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
      rw [ite_eq_left (k.mp y)]; exact ⟨rfl, (UInt64.sub_self _).symm⟩
    · rename_i y
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
      rw [ite_eq_right (mt k.mpr y)]; exact ⟨rfl, (UInt64.sub_zero _).symm⟩

theorem raise_ok {f a : UInt64} {u : Unit} {s t : SvmState} (h : raise f a s = .ok u t) : t = s.writeU64 f (s.readU64 f + a) := by
  steps [raise] at h; exact h.2

theorem ran_refl (s : SvmState) : Ran 0 s s := (Uses.refl s).ran

theorem record_ok {way q h token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) : Ran 0 s t ∧ (q ≠ 0 ∨ h ≠ 0 → Owes t request q h) := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨_, _, a3, e5⟩ := bind_ok.mp e4
  rw [reads a3] at e5
  obtain ⟨_, _, a4, e6⟩ := bind_ok.mp e5
  rw [reads a4] at e6
  have z1 : Ran 0 s t1 := by rw [raise_ok r1]; exact ran_field (ran_refl s) ap (by decide)
  have z2 : Ran 0 s t2 := by rw [raise_ok r2]; exact ran_field z1 ap (by decide)
  have last : ∃ t3, Ran 0 s t3 ∧ (if (q != 0 || h != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares h
      else pure () : SolanaM Unit) t3 = .ok u t := by
    dsimp only at e6
    split at e6
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact ran_field z2 ap (by decide), e7⟩
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact ran_field z2 ap (by decide), e7⟩
  obtain ⟨t3, z3, e⟩ := last
  split at e
  · steps [bind_ok] at e
    subst e
    have f1 := field_high (o := Req.state) ar (by decide)
    have f2 := field_high (o := Req.owedQuote) ar (by decide)
    have f3 := field_high (o := Req.owedShares) ar (by decide)
    have e0 : (request + 88).toNat = request.toNat + 88 := by have := ar.2; exact plus (by simp; omega)
    have at' (o : UInt64) (l : o.toNat ≤ 512) : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := by have := ar.2; rw [plus (by omega), e0]
    have g1 : (request + 88 + Req.state).toNat = request.toNat + 88 + 11 := at' Req.state (by decide)
    have g2 : (request + 88 + Req.owedQuote).toNat = request.toNat + 88 + 184 := at' Req.owedQuote (by decide)
    have g3 : (request + 88 + Req.owedShares).toNat = request.toNat + 88 + 192 := at' Req.owedShares (by decide)
    have w2 := wrote64 (t3.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8) (p := request + 88 + Req.owedQuote) (v := q) (by omega)
    have w3 := wrote64 ((t3.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64 (request + 88 + Req.owedQuote) q) (p := request + 88 + Req.owedShares) (v := h) (by omega)
    refine ⟨((z3.wrote (wrote8 _) f1.1).wrote w2 f2.1).wrote w3 f3.1, fun _ => ⟨?_, ?_, SvmState.readU64_writeU64_same ..⟩⟩
    · refine (w3.mem _ (by omega)).trans ((w2.mem _ (by omega)).trans ?_); simp [SvmState.writeU8]
    · rw [w3.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
  · rename_i n
    obtain ⟨-, rfl⟩ := pure_ok.mp e
    exact ⟨z3, fun k => absurd (by simpa using k : (q != 0 || h != 0) = true) n⟩

/-! ### Closing -/

theorem into {A : Nat → Prop} {b m : Nat} {s t : SvmState} (w : Wrote b m s t) (h : ∀ x, b ≤ x ∧ x < b + m → A x) : Touched A s t :=
  ⟨fun x k => w.mem x (by have := mt (h x.toNat) k; omega), w.sp, w.calls⟩
theorem touched_both {A : Nat → Prop} {s t u : SvmState} (a : Touched A s t) (b : Touched A t u) : Touched A s u :=
  ⟨fun x k => (b.mem x k).trans (a.mem x k), b.sp.trans a.sp, b.calls.trans a.calls⟩

/-- Closing a lot changes the lot and the balance of the receiver only. -/
theorem lot_rest {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeLot a dest s = .ok u t) (w1 : Account a) (w2 : Account dest) :
    Touched (fun x => a.toNat ≤ x ∧ x < a.toNat + 192 ∨ dest.toNat + 72 ≤ x ∧ x < dest.toNat + 80) s t := by
  have l1 := w1.2; have l2 := w2.2
  steps [closeLot, giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, _, s4, c4, -, rfl⟩ := h
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have at2 (o : UInt64) (l : o.toNat ≤ 512) : (AccountView.dataPtr a + o).toNat = a.toNat + 88 + o.toNat := by
    have e : (AccountView.dataPtr a).toNat = a.toNat + 88 := at' 88 (by decide)
    rw [plus (by omega), e]
  have d0 : (AccountView.dataPtr a).toNat = a.toNat + 88 := at' 88 (by decide)
  have d32 : (AccountView.dataPtr a + 32).toNat = a.toNat + 88 + 32 := at2 32 (by decide)
  have d64 : (AccountView.dataPtr a + 64).toNat = a.toNat + 88 + 64 := at2 64 (by decide)
  have d96 : (AccountView.dataPtr a + 96).toNat = a.toNat + 88 + 96 := at2 96 (by decide)
  have o40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := at' 40 (by decide)
  have o80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := at' 80 (by decide)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := at' 72 (by decide)
  have e72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  refine touched_both (into (clear_ok c1 (by omega)) (fun x k => by omega)) ?_
  refine touched_both (into (clear_ok c2 (by omega)) (fun x k => by omega)) ?_
  refine touched_both (into (clear_ok c3 (by omega)) (fun x k => by omega)) ?_
  refine touched_both (into (wrote64 _ (p := AccountView.dataPtr a + 96) (v := 0) (by omega)) (fun x k => by omega)) ?_
  refine touched_both (into (wrote64 _ (p := a + ABI.accDataLenOffset) (v := 0) (by omega)) (fun x k => by omega)) ?_
  refine touched_both (into (clear_ok c4 (by omega)) (fun x k => by omega)) ?_
  exact touched_both (into (wrote64 _ (p := a + ABI.accLamportsOffset) (v := 0) (by omega)) (fun x k => by omega))
    (into (wrote64 _ (p := dest + ABI.accLamportsOffset) (by omega)) (fun x k => by omega))

theorem ended_ok {way token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (h : closeEnded way s = .ok u t)
    (p : Party s way token pool owner request lot) : Spent t request ∧ ∀ q h, Owes s request q h → Owes t request q h := by
  obtain ⟨-, ao, ar, al⟩ := p.accounts
  obtain ⟨d1, d2, d3⟩ := p.apart
  have l1 := ar.2
  have x : extent = 10328 := rfl
  unfold closeEnded at h
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at h1
  obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2] at h2
  obtain ⟨_, _, a3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, k3⟩ := load64_ok.mp a3
  rw [k3, p.words.2.2.2.1, p.words.2.2.1, p.words.2.2.2.2] at h3
  dsimp only at h3
  have two : ∃ m, (m = s ∨ lot ≠ request ∧ ∃ x, closeLot lot owner s = .ok x m) ∧ (do
      if (← loadU8 (AccountView.dataPtr request) Req.state).toUInt64 == statePending then closeRequest request owner : SolanaM Unit) m = .ok u t := by
    split at h3
    · rename_i ne
      obtain ⟨x, m, c, h4⟩ := bind_ok.mp h3
      exact ⟨m, .inr ⟨by simpa using ne, x, c⟩, h4⟩
    · exact ⟨s, .inl rfl, h3⟩
  obtain ⟨m, c, h⟩ := two
  have keep : ∀ q h, Owes s request q h → Owes m request q h := by
    rcases c with rfl | ⟨ne, _, c⟩
    · exact fun _ _ h => h
    · skip
      have w := lot_rest c al ao
      have e1 : (request + 88).toNat = request.toNat + 88 := plus (by simp; omega)
      have at' (o : UInt64) (l : o.toNat ≤ 512) : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
      have f1 := at' Req.state (by decide); have f2 := at' Req.owedQuote (by decide); have f3 := at' Req.owedShares (by decide)
      have n1 : Req.state.toNat = 11 := rfl
      have n2 : Req.owedQuote.toNat = 184 := rfl
      have n3 : Req.owedShares.toNat = 192 := rfl
      have far : lot.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ lot.toNat := d1.resolve_left ne
      have own : request.toNat = owner.toNat ∨ request.toNat + extent ≤ owner.toNat ∨ owner.toNat + extent ≤ request.toNat := d2.imp (congrArg _) id
      intro q h ⟨o1, o2, o3⟩
      exact ⟨(w.mem _ (by omega)).trans o1, w.word o2 (by omega) (fun x k => by omega), w.word o3 (by omega) (fun x k => by omega)⟩
  obtain ⟨_, _, a, h'⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := load8_ok.mp a
  rw [k] at h'
  split at h'
  · rename_i z
    refine ⟨.inl (closed_ok h' ar ao d2), fun q h' o => ?_⟩
    have k := (keep q h' o).1
    change ((SvmState.readU8 m (request + 88 + Req.state)).toUInt64 == statePending) = true at z
    rw [k] at z; exact absurd z (by decide)
  · rename_i z
    obtain ⟨-, rfl⟩ := pure_ok.mp h'
    exact ⟨.inr fun e => z (beq_iff_eq.mpr e), keep⟩

/-- The bytes of the request account at `x` that name its owner program and its user are as they were. -/
def Named (x : UInt64) (s t : SvmState) : Prop :=
  ∀ a : UInt64, x.toNat + 40 ≤ a.toNat ∧ a.toNat < x.toNat + 72 ∨ x.toNat + 136 ≤ a.toNat ∧ a.toNat < x.toNat + 168 → t.mem a = s.mem a

theorem Named.refl (x : UInt64) (s : SvmState) : Named x s s := fun _ _ => rfl

theorem Named.trans {x : UInt64} {s t u : SvmState} (a : Named x s t) (b : Named x t u) : Named x s u :=
  fun y h => (b y h).trans (a y h)

theorem named_kept {x : UInt64} {s t : SvmState} (ax : Account x) (k : Kept x s t) : Named x s t := by
  intro a h
  have := ax.2
  exact k.mem a ⟨by omega, by omega, by omega⟩

theorem named_above {x : UInt64} {s t : SvmState} (ax : Account x) (h : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) :
    Named x s t := by
  intro a k
  have := ax.1
  exact h a (by omega)

theorem named_uses {n : Nat} {x : UInt64} {s t : SvmState} (ax : Account x) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (u : Uses n s t) :
    Named x s t := named_above ax fun a l => u.mem a (by omega)

/-- What the two keys of `Named` say. -/
theorem Named.keys {x : UInt64} {s t : SvmState} (ax : Account x) (h : Named x s t) :
    readPubkey t (x + 40) = readPubkey s (x + 40) ∧ readPubkey t (x + 88 + Req.user) = readPubkey s (x + 88 + Req.user) := by
  have x2 := ax.2
  have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  have e136 : (x + 88 + Req.user).toNat = x.toNat + 136 := by
    rw [UInt64.add_assoc]; exact plus (n := 136) (by change x.toNat + 136 < 2 ^ 64; omega)
  exact ⟨key_same (by omega) fun a l r => h a (.inl (by omega)), key_same (by omega) fun a l r => h a (.inr (by omega))⟩

/-- Closing what has ended leaves a receipt's owner program and user as they are. -/
theorem ended_named {way token pool owner request lot q h : UInt64} {u : Unit} {s t : SvmState} (e : closeEnded way s = .ok u t)
    (p : Party s way token pool owner request lot) (o : Owes s request q h) : Named request s t := by
  obtain ⟨-, ao, ar, al⟩ := p.accounts
  obtain ⟨d1, d2, d3⟩ := p.apart
  have l1 := ar.2
  have x : extent = 10328 := rfl
  unfold closeEnded at e
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at h1
  obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2] at h2
  obtain ⟨_, _, a3, h3⟩ := bind_ok.mp h2
  obtain ⟨rfl, k3⟩ := load64_ok.mp a3
  rw [k3, p.words.2.2.2.1, p.words.2.2.1, p.words.2.2.2.2] at h3
  dsimp only at h3
  have two : ∃ m, (m = s ∨ lot ≠ request ∧ ∃ y, closeLot lot owner s = .ok y m) ∧ (do
      if (← loadU8 (AccountView.dataPtr request) Req.state).toUInt64 == statePending then closeRequest request owner : SolanaM Unit) m = .ok u t := by
    split at h3
    · rename_i ne
      obtain ⟨y, m, c, h4⟩ := bind_ok.mp h3
      exact ⟨m, .inr ⟨by simpa using ne, y, c⟩, h4⟩
    · exact ⟨s, .inl rfl, h3⟩
  obtain ⟨m, c, hm⟩ := two
  have e1 : (request + 88).toNat = request.toNat + 88 := plus (by simp; omega)
  have estate : (request + 88 + Req.state).toNat = request.toNat + 99 := by
    rw [UInt64.add_assoc]; exact plus (n := 99) (by change request.toNat + 99 < 2 ^ 64; omega)
  have named : Named request s m ∧ m.mem (request + 88 + Req.state) = s.mem (request + 88 + Req.state) := by
    rcases c with rfl | ⟨ne, _, c⟩
    · exact ⟨Named.refl _ _, rfl⟩
    · have w := lot_rest c al ao
      have far : lot.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ lot.toNat := d1.resolve_left ne
      have own : request.toNat = owner.toNat ∨ request.toNat + extent ≤ owner.toNat ∨ owner.toNat + extent ≤ request.toNat := d2.imp (congrArg _) id
      exact ⟨fun a k => w.mem a (by omega), w.mem _ (by omega)⟩
  obtain ⟨_, _, a, h'⟩ := bind_ok.mp hm
  obtain ⟨rfl, k⟩ := load8_ok.mp a
  rw [k] at h'
  split at h'
  · rename_i z
    change ((SvmState.readU8 m (request + 88 + Req.state)).toUInt64 == statePending) = true at z
    have st : SvmState.readU8 m (request + 88 + Req.state) = stateCollectible.toUInt8 := named.2.trans o.1
    rw [st] at z
    exact absurd z (by decide)
  · obtain ⟨-, rfl⟩ := pure_ok.mp h'
    exact named.1

/-- The writes of `recordEnd` leave the request's owner program and user as they are. -/
theorem record_named {way q h token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) (apart : request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat) :
    Named request s t := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  have x : extent = 10328 := rfl
  have w (y : SvmState) (f v : UInt64) (k : f.toNat + 8 < 2 ^ 64)
      (d : f.toNat + 8 ≤ request.toNat + 40 ∨ request.toNat + 168 ≤ f.toNat ∨ request.toNat + 72 ≤ f.toNat ∧ f.toNat + 8 ≤ request.toNat + 136) :
      Named request y (y.writeU64 f v) := fun a r => (wrote64 y (p := f) (v := v) k).mem a (by omega)
  have poolField (y : SvmState) (o v : UInt64) (l : o.toNat ≤ 4096) : Named request y (y.writeU64 (pool + 88 + o) v) := by
    have f := (field_high (o := o) ap l).2
    have e : (pool + 88 + o).toNat = pool.toNat + 88 + o.toNat := by
      rw [UInt64.add_assoc]
      have e1 : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
      have := ap.2
      rw [plus (by omega), e1]; omega
    exact w y _ v f (by omega)
  have e0 : (request + 88).toNat = request.toNat + 88 := by have := ar.2; exact plus (by simp; omega)
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := by have := ar.2; rw [plus (by omega), e0]
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨_, _, a3, e5⟩ := bind_ok.mp e4
  rw [reads a3] at e5
  obtain ⟨_, _, a4, e6⟩ := bind_ok.mp e5
  rw [reads a4] at e6
  have z1 : Named request s t1 := by rw [raise_ok r1]; exact poolField _ _ _ (by decide)
  have z2 : Named request s t2 := by rw [raise_ok r2]; exact z1.trans (poolField _ _ _ (by decide))
  have last : ∃ t3, Named request s t3 ∧ (if (q != 0 || h != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares h
      else pure () : SolanaM Unit) t3 = .ok u t := by
    dsimp only at e6
    split at e6
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (poolField _ _ _ (by decide)), e7⟩
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact z2.trans (poolField _ _ _ (by decide)), e7⟩
  obtain ⟨t3, z3, e⟩ := last
  split at e
  · steps [bind_ok] at e
    subst e
    have g1 : (request + 88 + Req.state).toNat = request.toNat + 88 + 11 := at' Req.state (by decide)
    have g2 : (request + 88 + Req.owedQuote).toNat = request.toNat + 88 + 184 := at' Req.owedQuote (by decide)
    have g3 : (request + 88 + Req.owedShares).toNat = request.toNat + 88 + 192 := at' Req.owedShares (by decide)
    have f2 := (field_high (o := Req.owedQuote) ar (by decide)).2
    have f3 := (field_high (o := Req.owedShares) ar (by decide)).2
    have s1 : Named request t3 (t3.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8) :=
      fun a r => (wrote8 t3 (p := request + 88 + Req.state)).mem a (by omega)
    exact ((z3.trans s1).trans (w _ _ _ f2 (by omega))).trans (w _ _ _ f3 (by omega))
  · obtain ⟨-, rfl⟩ := pure_ok.mp e
    exact z3

/-! ### The asset goes back -/

theorem data_word {b o : UInt64} (ab : Account b) (l : o.toNat ≤ 4096) : (b + 88 + o).toNat = b.toNat + 88 + o.toNat := by
  have e1 : (88 + o).toNat = 88 + o.toNat := plus (by change 88 + o.toNat < 2 ^ 64; omega)
  have := ab.2
  rw [UInt64.add_assoc, plus (by omega), e1]; omega

/-- Ending a request writes the four counters of the pool that stand from offset 560 to 592 of its data, and the data of the
    request. Nothing else. -/
theorem record_elsewhere {way q h token pool owner request lot : UInt64} {u : Unit} {s t : SvmState} (e : recordEnd way q h s = .ok u t)
    (p : Party s way token pool owner request lot) (a : UInt64)
    (np : a.toNat < pool.toNat + 88 + 560 ∨ pool.toNat + 88 + 592 ≤ a.toNat)
    (nr : a.toNat < request.toNat + 88 ∨ request.toNat + 288 ≤ a.toNat) : t.mem a = s.mem a := by
  have ap := p.accounts.1; have ar := p.accounts.2.2.1
  have pb := ap.2; have rb := ar.2
  have r88 : (request + 88).toNat = request.toNat + 88 := plus (by simp; omega)
  have pw (y : SvmState) (o v : UInt64) (l : 560 ≤ o.toNat ∧ o.toNat ≤ 584) : (y.writeU64 (pool + 88 + o) v).mem a = y.mem a := by
    have e := data_word (o := o) ap (by omega)
    exact (wrote64 y (p := pool + 88 + o) (by omega)).mem a (by omega)
  have rw64 (y : SvmState) (o v : UInt64) (l : o.toNat ≤ 192) : (y.writeU64 (request + 88 + o) v).mem a = y.mem a := by
    have e : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := data_word ar (by omega)
    exact (wrote64 y (p := request + 88 + o) (by omega)).mem a (by omega)
  have rw8 (y : SvmState) (o : UInt64) (v : UInt8) (l : o.toNat ≤ 192) : (y.writeU8 (request + 88 + o) v).mem a = y.mem a := by
    have e : (request + 88 + o).toNat = request.toNat + 88 + o.toNat := data_word ar (by omega)
    exact (wrote8 y (p := request + 88 + o) (v := v)).mem a (by omega)
  unfold recordEnd at e
  obtain ⟨_, _, a1, e1⟩ := bind_ok.mp e
  obtain ⟨rfl, k1⟩ := load64_ok.mp a1
  rw [k1] at e1
  obtain ⟨_, _, a2, e2⟩ := bind_ok.mp e1
  obtain ⟨rfl, k2⟩ := load64_ok.mp a2
  rw [k2, p.words.2.1, p.words.2.2.2.1] at e2
  obtain ⟨_, t1, r1, e3⟩ := bind_ok.mp e2
  obtain ⟨_, t2, r2, e4⟩ := bind_ok.mp e3
  obtain ⟨_, _, a3, e5⟩ := bind_ok.mp e4
  rw [reads a3] at e5
  obtain ⟨_, _, a4, e6⟩ := bind_ok.mp e5
  rw [reads a4] at e6
  have z1 : t1.mem a = s.mem a := by rw [raise_ok r1]; exact pw _ _ _ (by decide)
  have z2 : t2.mem a = s.mem a := by rw [raise_ok r2]; exact (pw _ _ _ (by decide)).trans z1
  have last : ∃ t3 : SvmState, t3.mem a = s.mem a ∧ (if (q != 0 || h != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares h
      else pure () : SolanaM Unit) t3 = .ok u t := by
    dsimp only at e6
    split at e6
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact (pw _ _ _ (by decide)).trans z2, e7⟩
    · obtain ⟨_, t3, r3, e7⟩ := bind_ok.mp e6
      exact ⟨t3, by rw [(lower_ok r3).2]; exact (pw _ _ _ (by decide)).trans z2, e7⟩
  obtain ⟨t3, z3, e⟩ := last
  split at e
  · steps [bind_ok] at e
    subst e
    exact ((rw64 _ _ _ (by decide)).trans ((rw64 _ _ _ (by decide)).trans (rw8 _ _ _ (by decide)))).trans z3
  · obtain ⟨-, rfl⟩ := pure_ok.mp e
    exact z3

/-- `payAsset` is one payment, and none when the amount is zero; then it writes to the stack alone. -/
theorem asset_as {way escrow dest mint amount token pool owner request lot : UInt64} {s : SvmState} {c : Calls} (p : Party s way token pool owner request lot)
    (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account dest) (a3 : Account mint)
    (seen : amount ≠ 0 → ∀ m i, Unwritten s m → Asks ⟨token, escrow, mint, dest, pool, amount⟩ m i → c m i) :
    Runs (if amount = 0 then [] else [c]) (fun t => Ran 528 s t ∧ (amount = 0 → ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a))
      (payAsset way escrow dest mint amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payAsset
  refine .next fun args s0 al => .next fun _ s1 st1 => .next fun _ t st2 => ?_
  obtain rfl := store64_ok.mp st1
  obtain rfl := store64_ok.mp st2
  obtain ⟨us, sp, e, r1, r2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have w := (p.keep us.ran).words
  refine next_load64 <| next_load64 ?_
  rw [w.1, w.2.1]
  have k := escrow_as (c := c) (token := token) (source := escrow) (dest := dest) (pool := pool) (args := args)
    (s := (s0.writeU64 (args + 0) mint).writeU64 (args + 8) amount) (by rw [sp]; omega) (by rw [sp]; omega) (by rw [sp]; omega) a1 (by rw [r1]; exact a3) a2 p.accounts.1
    (fun nz m j h q => by
      rw [r2] at nz
      rw [r1, r2] at q
      exact seen nz m j (fun x l => (h x (by rw [sp]; omega)).trans (us.mem x l)) q)
  rw [r2] at k
  refine ⟨k.1, fun u t e => ⟨us.ran.trans (k.2 u t e), fun z x h => ?_⟩⟩
  unfold payFromEscrow at e
  obtain ⟨_, _, a, e⟩ := bind_ok.mp e
  obtain ⟨rfl, rfl⟩ := load64_ok.mp a
  rw [r2, ite_eq_right (by simp [z])] at e
  obtain ⟨-, rfl⟩ := pure_ok.mp e
  exact us.mem x h

theorem asset_runs {way escrow dest mint amount token pool owner request lot : UInt64} {s : SvmState} (p : Party s way token pool owner request lot)
    (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account dest) (a3 : Account mint) :
    Runs (payment ⟨token, escrow, mint, dest, pool, amount⟩) (fun t => Ran 528 s t ∧ (amount = 0 → ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → t.mem a = s.mem a))
      (payAsset way escrow dest mint amount) s :=
  asset_as p room top a1 a2 a3 fun _ _ _ _ p => p

/-- `owed` of the asset stays with the pool as a receipt: quote for a deposit (`kind` 0), shares for a redemption. -/
def Kept (t : SvmState) (request : UInt64) (kind : UInt8) (owed : UInt64) : Prop :=
  Spent t request ∧ (owed ≠ 0 → if kind == 0 then Owes t request owed 0 else Owes t request 0 owed)

/-- **The asset of a request goes back whole.** Either the full amount is paid to an account that the user controls,
    or the full amount stays recorded as owed to the user. In both cases the request is finished. -/
theorem back_runs {way escrow dest mint token pool owner request lot : UInt64} {s : SvmState} (p : Party s way token pool owner request lot)
    (room : 528 ≤ s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account dest) (a3 : Account mint)
    (far : paid s dest (readPubkey s (mint + 8)) (readPubkey s (owner + 8)) (s.readU64 (request + 88 + Req.amount)) ≠ 0 →
      (dest.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ dest.toNat) ∧ (dest.toNat + extent ≤ request.toNat ∨ request.toNat + extent ≤ dest.toNat)) :
    let amount := s.readU64 (request + 88 + Req.amount)
    let pay := paid s dest (readPubkey s (mint + 8)) (readPubkey s (owner + 8)) amount
    Runs (paidTo ⟨token, escrow, mint, dest, pool, pay⟩ (readPubkey s (owner + 8))) (fun t => Kept t request (s.readU8 (request + 88 + Req.kind)) (amount - pay) ∧
      (amount - pay ≠ 0 → request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat → Named request s t))
      (giveAssetBack way escrow dest mint) s := by
  intro amount pay
  dsimp only [paidTo]
  unfold giveAssetBack
  refine next_load64 ?_
  rw [p.words.2.2.2.1]
  refine next_load64 <| .next fun v t e => ?_
  obtain ⟨rfl, v'⟩ := owed_ok e p
  change v = amount - pay at v'
  subst v'
  refine next_load8 <| ?_
  dsimp only
  have tail (f : SolanaM Unit) [Silent f] (P : SvmState → Prop)
      (hf : ∀ x t1, f t = .ok x t1 → Ran 0 t t1 ∧ (pay ≠ 0 → readPubkey t1 (dest + 88 + Tok.owner) = readPubkey t (dest + 88 + Tok.owner)) ∧ (amount - pay ≠ 0 → P t1) ∧
        (request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat → Named request t t1))
      (of : ∀ t1, P t1 → ∃ q h, Owes t1 request q h)
      (keeps : ∀ t1 t2, (∀ q h, Owes t1 request q h → Owes t2 request q h) → P t1 → P t2) :
      Runs (ite (pay = 0) [] [fun m i => Asks ⟨token, escrow, mint, dest, pool, pay⟩ m i ∧ ownerIn m dest = readPubkey t (owner + 8)])
        (fun t' => Spent t' request ∧ (amount - pay ≠ 0 → P t') ∧
        (amount - pay ≠ 0 → request.toNat + extent ≤ pool.toNat ∨ pool.toNat + extent ≤ request.toNat → Named request t t'))
        (do f; payAsset way escrow dest mint (amount - (amount - pay)); closeEnded way) t := by
    refine .next fun x t1 r1 => ?_
    obtain ⟨r, own, o, n1⟩ := hf x t1 r1
    have q1 := r.room; have q2 := r.low
    have p1 := p.keep r
    have back : amount - (amount - pay) = pay := by show amount - (amount - paid ..) = paid ..; rcases paid_or (s := t) (dest := dest) (m := readPubkey t (mint + 8)) (o := readPubkey t (owner + 8)) (amount := amount) with h | h <;> rw [h] <;> simp
    have k := asset_as p1 (amount := pay) (c := fun m i => Asks ⟨token, escrow, mint, dest, pool, pay⟩ m i ∧ ownerIn m dest = readPubkey t (owner + 8))
      (by omega) (by omega) a1 a2 a3 (fun nz m j h q => ⟨q, (ownerIn_unwritten h (by omega) a2).trans ((own nz).trans (paid_holds nz).2.2.2.1)⟩)
    rw [back, ← List.append_nil (ite (pay = 0) _ _)]
    refine .part k.1 fun _ t2 e2 => .done fun _ t3 e3 => ?_
    obtain ⟨r2, quiet⟩ := k.2 _ _ e2
    obtain ⟨spent, keep⟩ := ended_ok e3 (p1.keep r2)
    have none (n : amount - pay ≠ 0) : pay = 0 :=
      paid_or.elim (fun h => absurd (by show amount - paid .. = 0; rw [h]; exact UInt64.sub_self _) n) id
    have still (n : amount - pay ≠ 0) (q h : UInt64) (ow : Owes t1 request q h) : Owes t2 request q h := by
      have m := quiet (none n)
      have ar := p.accounts.2.2.1
      exact ⟨(above_record (fun a l => m a (by omega)) ar (by decide)).trans ow.1,
        (above_data (fun a l => m a (by omega)) ar (by decide)).trans ow.2.1,
        (above_data (fun a l => m a (by omega)) ar (by decide)).trans ow.2.2⟩
    refine ⟨spent, fun n => keeps _ _ keep (keeps _ _ (still n) (o n)), fun n ap => ?_⟩
    obtain ⟨q, h, ow⟩ := of _ (o n)
    have m := quiet (none n)
    exact ((n1 ap).trans (named_above p.accounts.2.2.1 fun a l => m a (by omega))).trans
      (ended_named e3 (p1.keep r2) (still n q h ow))
  have kept {q h : UInt64} {x : Unit} {t1 : SvmState} (r : recordEnd way q h t = .ok x t1) (n : pay ≠ 0) :
      readPubkey t1 (dest + 88 + Tok.owner) = readPubkey t (dest + 88 + Tok.owner) := by
    have apart := far n
    have big := a2.2
    have x : extent = 10328 := rfl
    have e88 : (dest + 88).toNat = dest.toNat + 88 := plus (by simp; omega)
    have e120 : (dest + 88 + Tok.owner).toNat = dest.toNat + 120 := by rw [plus (by simp [Tok.owner]; omega), e88]; rfl
    exact key_same (by omega) fun y y1 y2 => record_elsewhere r p y (by omega) (by omega)
  unfold Kept
  by_cases k : (t.readU8 (AccountView.dataPtr request + Req.kind) == 0) = true
  · simp only [show (t.readU8 (request + 88 + Req.kind) == 0) = true from k, ite_true]
    rw [ite_eq_left (show (t.readU8 (AccountView.dataPtr request + Req.kind) == 0) = true from k)]
    have z := tail (recordEnd way (amount - pay) 0) (fun t => Owes t request (amount - pay) 0)
      (fun x t1 r => ⟨(record_ok r p).1, fun n => kept r n, fun n => (record_ok r p).2 (.inl n), record_named r p⟩) (fun _ o => ⟨_, _, o⟩) (fun _ _ h => h _ _)
    exact ⟨z.1, fun a t' r => have y := z.2 a t' r; ⟨⟨y.1, y.2.1⟩, y.2.2⟩⟩
  · simp only [show ¬ (t.readU8 (request + 88 + Req.kind) == 0) = true from k]
    rw [ite_eq_right (show ¬ (t.readU8 (AccountView.dataPtr request + Req.kind) == 0) = true from k)]
    have z := tail (recordEnd way 0 (amount - pay)) (fun t => Owes t request 0 (amount - pay))
      (fun x t1 r => ⟨(record_ok r p).1, fun n => kept r n, fun n => (record_ok r p).2 (.inr n), record_named r p⟩) (fun _ o => ⟨_, _, o⟩) (fun _ _ h => h _ _)
    exact ⟨z.1, fun a t' r => have y := z.2 a t' r; ⟨⟨y.1, y.2.1⟩, y.2.2⟩⟩

/-! ### CancelLpRequest -/

theorem allowed_ok {arr r : UInt64} {b : Bool} {u : Unit} {s t : SvmState} (h : checkCancellation arr r b s = .ok u t) (room : 40 ≤ s.stackSp.toNat) : Uses 40 s t := by
  unfold checkCancellation at h
  obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
  rw [reads a1] at h1
  obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
  rw [reads a2] at h2
  split at h2
  · rw [reads h2]; exact (Uses.refl _).more (Nat.zero_le _)
  · obtain ⟨p, s0, al, h3⟩ := bind_ok.mp h2
    obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
    have n : (40 : UInt64).toNat = 40 := rfl
    have w : UInt64.toNat p + 40 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
    obtain ⟨_, s1, c, h4⟩ := bind_ok.mp h3
    steps [readClock] at c
    obtain ⟨_, _, k, -, -, rfl⟩ := c
    rw [@reads _ _ (by repeat' (first | infer_instance | refine @reads_bind _ _ _ _ ?_ (fun _ => ?_))) _ _ _ h4]
    exact us.wrote (clock_wrote k w) (by omega)

theorem writes_iff {a : UInt64} {u : Unit} {s t : SvmState} : Wrapper.requireWritable a s = .ok u t ↔ (s.readU8 (a + 2) != 0) = true ∧ t = s := by
  simp only [Wrapper.requireWritable, bind_ok, writable_ok, require_ok]
  exact ⟨fun ⟨_, _, ⟨h, e⟩, k, l⟩ => by subst e; subst h; exact ⟨k, l⟩, fun ⟨h, l⟩ => ⟨_, _, ⟨rfl, rfl⟩, h, l⟩⟩

theorem caller_ok {arr program count p : UInt64} {s t : SvmState} {n : Nat} (h : checkCancelAccounts arr program count s = .ok p t) (i : Input s arr n) (big : 10 < n)
    (room : 184 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    p = a 1 + 88 ∧ Uses 184 s t ∧ s.readU8 (a 0 + 1) ≠ 0 ∧ IsPool s (a 1) program ∧ readPubkey t (a 10 + 8) = tokenProgram := by
  intro a
  have fin : (do
      let p ← lpPool (← acc arr 1) program
      requireKey (← acc arr 2) (p + Pool.market) errPosition
      requireKey (← acc arr 3) (p + Pool.feed) errPosition
      requireKey (← acc arr 4) (p + Pool.mintRef) errPosition
      requireTokenProgram (← acc arr 10)
      return p : SolanaM Ptr) s = .ok p t → p = a 1 + 88 ∧ Uses 184 s t ∧ IsPool s (a 1) program ∧ readPubkey t (a 10 + 8) = tokenProgram := by
    intro e
    steps [acc_ok, key_ok, token_ok] at e
    obtain ⟨_, _, pl, -, -, -, tk, rfl, rfl⟩ := e
    obtain ⟨rfl, us, ip⟩ := pool_ok pl room
    rw [i.same us.ran 10 big] at tk
    exact ⟨rfl, us, ip, tk⟩
  unfold checkCancelAccounts at h
  simp only [bind_ok, acc_ok, signed_ok, writes_iff, and_assoc, exists_and_left, exists_eq_left] at h
  obtain ⟨signed, -, -, -, -, -, _, _, _, _, _, _, h⟩ := h
  have k := fin (by
    split at h
    · obtain ⟨_, _, a1, h1⟩ := bind_ok.mp h
      obtain ⟨rfl, -⟩ := acc_ok.mp a1
      rw [reads a1] at h1
      obtain ⟨_, _, a2, h2⟩ := bind_ok.mp h1
      rw [writes_ok a2] at h2
      exact h2
    · exact h)
  exact ⟨k.1, k.2.1, signed, k.2.2⟩

theorem reserved_ok {lot pool r program : UInt64} {u : Unit} {s t : SvmState} (h : reservedLot lot pool r program s = .ok u t) (room : 232 ≤ s.stackSp.toNat) : Uses 232 s t := by
  steps [reservedLot, lotSeeds, key_ok] at h
  obtain ⟨-, -, -, -, -, -, -, m, _, al, _, _, ⟨_, _, h1, _, _, h2, h3⟩, h4⟩ := h
  obtain ⟨z, -, us⟩ := alloc_ok al (by decide) room
  have n : recordBlock.toNat = 232 := rfl
  have w : UInt64.toNat m + 232 < 2 ^ 64 := by have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt; omega
  exact us.wrote ((((in32 (by decide) w).also (start_wrote h1 (by decide) w)).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also
    ((stored_wrote h4 (by decide) (by omega)).wide (Nat.le_refl _) (by omega))) (by omega)

/-- The block of five words that `Party` reads, filled one after the other. -/
theorem filled {way a b c d e : UInt64} {s s0 : SvmState} (al : stackAlloc Way.block s = .ok way s0) (room : 40 ≤ s.stackSp.toNat) :
    let t1 := s0.writeU64 (way + Way.token) a
    let t2 := t1.writeU64 (way + Way.pool) b
    let t3 := t2.writeU64 (way + Way.owner) c
    let t4 := t3.writeU64 (way + Way.request) d
    let t5 := t4.writeU64 (way + Way.lot) e
    way.toNat + 40 = s.stackSp.toNat ∧ t5.stackSp = way ∧ Uses 40 s s0 ∧ Uses 40 s t1 ∧ Uses 40 s t2 ∧ Uses 40 s t3 ∧ Uses 40 s t4 ∧ Uses 40 s t5 ∧
      t5.readU64 (way + Way.token) = a ∧ t5.readU64 (way + Way.pool) = b ∧ t5.readU64 (way + Way.owner) = c ∧ t5.readU64 (way + Way.request) = d ∧ t5.readU64 (way + Way.lot) = e := by
  intro t1 t2 t3 t4 t5
  obtain ⟨z, sp, us⟩ := alloc_ok al (by decide) room
  have n : Way.block.toNat = 40 := rfl
  have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
  have at' (o : UInt64) (l : o.toNat ≤ 40) : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
  have e0 : (way + Way.token).toNat = way.toNat + 0 := at' 0 (by decide)
  have e1 : (way + Way.pool).toNat = way.toNat + 8 := at' 8 (by decide)
  have e2 : (way + Way.owner).toNat = way.toNat + 16 := at' 16 (by decide)
  have e3 : (way + Way.request).toNat = way.toNat + 24 := at' 24 (by decide)
  have e4 : (way + Way.lot).toNat = way.toNat + 32 := at' 32 (by decide)
  have w1 : Wrote _ 8 s0 t1 := wrote64 s0 (by omega)
  have w2 : Wrote _ 8 t1 t2 := wrote64 t1 (by omega)
  have w3 : Wrote _ 8 t2 t3 := wrote64 t2 (by omega)
  have w4 : Wrote _ 8 t3 t4 := wrote64 t3 (by omega)
  have w5 : Wrote _ 8 t4 t5 := wrote64 t4 (by omega)
  have u1 := us.wrote w1 (by omega); have u2 := u1.wrote w2 (by omega); have u3 := u2.wrote w3 (by omega); have u4 := u3.wrote w4 (by omega); have u5 := u4.wrote w5 (by omega)
  refine ⟨by omega, sp, us, u1, u2, u3, u4, u5, ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same ..⟩
  · rw [w5.r64 (by omega) (by omega), w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega), w2.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
  · rw [w5.r64 (by omega) (by omega), w4.r64 (by omega) (by omega), w3.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
  · rw [w5.r64 (by omega) (by omega), w4.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..
  · rw [w5.r64 (by omega) (by omega)]; exact SvmState.readU64_writeU64_same ..

theorem paid_same {k : Nat} {s t : SvmState} {a x : UInt64} {m o : Pubkey} (u : Uses k s t) (n : Near s a ∧ Near s (a + 88)) : paid t a m o x = paid s a m o x := by
  unfold paid
  by_cases h : Holds s a m o
  · rw [ite_eq_left h, ite_eq_left (held_back h u n)]
  · rw [ite_eq_right h, ite_eq_right (fun k => h (k.same u n))]

theorem next_acc_same {α : Type} {l : List Calls} {P : SvmState → Prop} {s t : SvmState} {arr j : UInt64} {n k : Nat} {f : UInt64 → SolanaM α} (i : Input s arr n)
    (r : Ran k s t) (b : j.toNat < n) (h : Runs l P (f (s.readU64 (arr + 8 * j))) t) : Runs l P (acc arr j >>= f) t :=
  next_acc (by rw [i.same r j b]; exact h)

theorem next_reads {α β : Type} {l : List Calls} {P : SvmState → Prop} {s : SvmState} {m : SolanaM β} [Silent m] [Reads m] {f : β → SolanaM α}
    (h : ∀ x, m s = .ok x s → Runs l P (f x) s) : Runs l P (m >>= f) s := .next fun x t e => by have := reads e; subst this; exact h x e

/-- Escrow and mint belong to the kind of the request: quote for a deposit, shares for a redemption. -/
def OfKind (s : SvmState) (pool request escrow mint : UInt64) : Prop :=
  if s.readU8 (request + 88 + Req.kind) == 0 then readPubkey s (escrow + 8) = readPubkey s (pool + 88 + Pool.depositEscrow) ∧ readPubkey s (mint + 8) = quoteMint
  else readPubkey s (escrow + 8) = readPubkey s (pool + 88 + Pool.shareEscrow) ∧ readPubkey s (mint + 8) = readPubkey s (pool + 88 + Pool.shareMint)

theorem kind_ok {arr p r : UInt64} {u : Unit} {s t : SvmState} (h : checkCancelAsset arr p r s = .ok u t) :
    t = s ∧ (if s.readU8 (r + Req.kind) == 0 then readPubkey s (s.readU64 (arr + 8 * 7) + 8) = readPubkey s (p + Pool.depositEscrow) ∧ readPubkey s (s.readU64 (arr + 8 * 9) + 8) = quoteMint
      else readPubkey s (s.readU64 (arr + 8 * 7) + 8) = readPubkey s (p + Pool.shareEscrow) ∧ readPubkey s (s.readU64 (arr + 8 * 9) + 8) = readPubkey s (p + Pool.shareMint)) := by
  unfold checkCancelAsset at h
  obtain ⟨_, _, a, h1⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load8_ok.mp a
  rw [e] at h1
  split at h1
  · rename_i k
    steps [acc_ok, key_ok, quote_ok] at h1
    rw [ite_eq_left k]; exact ⟨h1.2.2, h1.1, h1.2.1⟩
  · rename_i k
    steps [acc_ok, key_ok] at h1
    rw [ite_eq_right k]; exact ⟨h1.2.2, h1.1, h1.2.1⟩


/-- What holds when `cancelLpRequest` succeeds: `a i` is the account at position `i`, `s` the state before, `t` after,
    `owed` the part of the asset that was not paid at once. -/
structure Returned (s t : SvmState) (program : UInt64) (a : UInt64 → UInt64) (owed : UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  /-- Pool and request belong to this program and to each other, and the request was pending. -/
  bound : IsPool s (a 1) program ∧ IsRequest s (a 5) (a 1) program ∧ (s.readU8 (a 5 + 88 + Req.state)).toUInt64 = statePending
  /-- The owner named is the user recorded in the request. -/
  owner : readPubkey s (a 6 + 8) = readPubkey s (a 5 + 88 + Req.user)
  /-- The Token program pays, out of the pool's escrow for this kind of request, in the asset of this kind. -/
  source : readPubkey s (a 10 + 8) = tokenProgram ∧ OfKind s (a 1) (a 5) (a 7) (a 9)
  /-- The user picks any usable account of their own; anyone else can only name the account recorded in the request. -/
  dest : if readPubkey s (a 0 + 8) = readPubkey s (a 5 + 88 + Req.user) then Holds s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8))
    else readPubkey s (a 8 + 8) = readPubkey s (a 5 + 88 + (if s.readU8 (a 5 + 88 + Req.kind) == 0 then Req.quoteAcc else Req.shareAcc))
  /-- The request is finished, and what was not paid is recorded as owed to the user. -/
  kept : Kept t (a 5) (s.readU8 (a 5 + 88 + Req.kind)) owed

/-- **CancelLpRequest.** It makes at most one call: the whole asset of the request, out of the pool's escrow, to an account
    that the user of the request controls: at the order, the destination's token owner is the user stored in the request. If
    the recorded account cannot take it, the whole asset stays owed to the user. -/
theorem cancel_request {arr program count : UInt64} {s : SvmState} (i : Input s arr 12) (own : Near s program) (room : 2048 ≤ s.stackSp.toNat) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let amount := s.readU64 (a 5 + 88 + Req.amount)
    let pay := paid s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8)) amount
    Runs (paidTo ⟨a 10, a 7, a 9, a 8, a 1, pay⟩ (readPubkey s (a 5 + 88 + Req.user))) (fun t => Returned s t program a (amount - pay))
      (cancelLpRequest arr program count) s := by
  intro a amount pay
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 12) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have n0 := near (in' 0 (by decide)) top; have n1 := near (in' 1 (by decide)) top; have n5 := near (in' 5 (by decide)) top; have n6 := near (in' 6 (by decide)) top
  have n7 := near (in' 7 (by decide)) top; have n8 := near (in' 8 (by decide)) top; have n9 := near (in' 9 (by decide)) top; have n10 := near (in' 10 (by decide)) top
  unfold cancelLpRequest
  refine .next fun _ t1 k1 => ?_
  obtain ⟨rfl, u1, signed, isPool, tok⟩ := caller_ok k1 i (by decide) (by omega)
  have q1 := u1.room
  refine next_acc_same i u1.ran (by decide) <| next_acc_same i u1.ran (by decide) <| .next fun _ t2 k2 => ?_
  obtain ⟨rfl, u2, isReq⟩ := request_ok k2 (by omega)
  have u := u1.trans u2
  have q := u.room; have q' := u.low
  refine next_load8 <| next_require fun pend => next_reads fun lotted _ => next_require fun _ => next_acc_same i u.ran (by decide) <| next_key fun user => .next fun _ t3 k3 => ?_
  obtain ⟨rfl, kind⟩ := kind_ok k3
  refine .next fun way s0 al => ?_
  obtain ⟨low, sp, v0, v1, v2, v3, v4, v5, w1, w2, w3, w4, w5⟩ := filled (a := a 10) (b := a 1) (c := a 6) (d := a 5) (e := a 11) al (by omega)
  refine next_acc_same i (u.trans v0).ran (by decide) <| .next fun _ _ st => ?_
  obtain rfl := store64_ok.mp st; clear st
  refine .next fun _ _ st => ?_
  obtain rfl := store64_ok.mp st; clear st
  refine next_acc_same i (u.trans v2).ran (by decide) <| .next fun _ _ st => ?_
  obtain rfl := store64_ok.mp st; clear st
  refine .next fun _ _ st => ?_
  obtain rfl := store64_ok.mp st; clear st
  refine next_acc_same i (u.trans v4).ran (by decide) <| .next fun _ t5 st => ?_
  have e5 := store64_ok.mp st; clear st
  change t5 = _ at e5
  have u5 := u.trans v5
  have party : Party _ way (a 10) (a 1) (a 6) (a 5) (a 11) := ⟨Nat.le_of_eq (congrArg UInt64.toNat sp), by omega, ⟨w1, w2, w3, w4, w5⟩,
    ⟨in' 1 (by decide), in' 6 (by decide), in' 5 (by decide), in' 11 (by decide)⟩, i.apart 11 5 (by decide) (by decide), i.apart 5 6 (by decide) (by decide),
    i.apart 11 6 (by decide) (by decide)⟩
  rw [← e5] at u5 party
  clear e5 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 sp
  have pool' := isPool
  have req' := isReq.same u1 n5 n1 own
  have user' : readPubkey s (a 6 + 8) = readPubkey s (a 5 + 88 + Req.user) := (u.name n6.1 (by decide)).symm.trans (user.trans (u.name n5.2 (by decide)))
  have pend' : (s.readU8 (a 5 + 88 + Req.state)).toUInt64 = statePending := by rw [← u.byte n5.2 (by decide)]; exact eq_of_beq pend
  have src : readPubkey s (a 10 + 8) = tokenProgram ∧ OfKind s (a 1) (a 5) (a 7) (a 9) := by
    refine ⟨(u1.name n10.1 (by decide)).symm.trans tok, ?_⟩
    rw [i.same u.ran 7 (by decide), i.same u.ran 9 (by decide), u.byte n5.2 (by decide), u.name n7.1 (by decide), u.name n9.1 (by decide), u.name n1.2 (by decide),
      u.name n1.2 (by decide), u.name n1.2 (by decide)] at kind
    exact kind
  -- the last step, from any state that the checks can have led to
  have last {k : Nat} {t8 : SvmState} (z : Uses k s t8) (kb : k ≤ 1024) (pt : Party t8 way (a 10) (a 1) (a 6) (a 5) (a 11))
      (dest : if readPubkey s (a 0 + 8) = readPubkey s (a 5 + 88 + Req.user) then Holds s (a 8) (readPubkey s (a 9 + 8)) (readPubkey s (a 6 + 8))
        else readPubkey s (a 8 + 8) = readPubkey s (a 5 + 88 + (if s.readU8 (a 5 + 88 + Req.kind) == 0 then Req.quoteAcc else Req.shareAcc))) :
      Runs (paidTo ⟨a 10, a 7, a 9, a 8, a 1, pay⟩ (readPubkey s (a 5 + 88 + Req.user))) (fun t => Returned s t program a (amount - pay))
        (giveAssetBack way (a 7) (a 8) (a 9)) t8 := by
    have z1 := z.room; have z2 := z.low
    have b := back_runs (escrow := a 7) (dest := a 8) (mint := a 9) pt (by omega) (by omega) (in' 7 (by decide)) (in' 8 (by decide)) (in' 9 (by decide))
      (fun h => have k := paid_holds h
        ⟨holds_apart k (by rw [above_word (fun x l => z.mem x (by omega)) (in' 1 (by decide)) (o := 80) (by decide), pool'.2.1]; decide) (i.apart 8 1 (by decide) (by decide)),
         holds_apart k (by rw [above_word (fun x l => z.mem x (by omega)) (in' 5 (by decide)) (o := 80) (by decide), req'.2.1]; decide) (i.apart 8 5 (by decide) (by decide))⟩)
    dsimp only at b
    rw [z.word n5.2 (by decide), z.name n9.1 (by decide), z.name n6.1 (by decide), paid_same z n8, z.byte n5.2 (by decide)] at b
    rw [← user']
    exact ⟨b.1, fun x t e => ⟨signed, ⟨pool', req', pend'⟩, user', src, dest, (b.2 x t e).1⟩⟩
  have rest {k : Nat} {t6 : SvmState} (z : Uses k s t6) (kb : k ≤ 900) (pt : Party t6 way (a 10) (a 1) (a 6) (a 5) (a 11)) :
      Runs (paidTo ⟨a 10, a 7, a 9, a 8, a 1, pay⟩ (readPubkey s (a 5 + 88 + Req.user))) (fun t => Returned s t program a (amount - pay)) (do
        let byOwner ← pubkeyEq (← keyAt arr 0) (a 5 + 88 + Req.user)
        checkCancellation arr (a 5 + 88) byOwner
        returnCancelled arr way (a 5 + 88) byOwner) t6 := by
    have z1 := z.room; have z2 := z.low
    refine .next fun _ _ k0 => ?_
    steps [keyAt, acc_ok] at k0
    obtain ⟨rfl, rfl⟩ := k0
    refine .next fun by' _ k1 => ?_
    obtain ⟨b, rfl⟩ := (pubkeyEq_ok_iff ..).mp k1
    refine .next fun _ t7 k2 => ?_
    have y := allowed_ok k2 (by omega)
    have zy := z.trans y
    have pt := pt.keep y.ran
    rw [i.same z.ran 0 (by decide)] at b
    change by' = decide (readPubkey _ (a 0 + 8) = _) at b
    rw [z.name n0.1 (by decide), z.name n5.2 (by decide)] at b
    unfold returnCancelled
    refine next_acc_same i zy.ran (by decide) <| next_acc_same i zy.ran (by decide) ?_
    split
    · rename_i yes
      have same : readPubkey s (a 0 + 8) = readPubkey s (a 5 + 88 + Req.user) := of_decide_eq_true (b.symm.trans yes)
      refine .next fun _ _ k3 => ?_
      steps [keyAt, acc_ok] at k3
      obtain ⟨rfl, rfl⟩ := k3
      refine .next fun ok _ k4 => ?_
      obtain ⟨rfl, held⟩ := usable_ok k4
      refine next_require fun yes' => next_acc_same i zy.ran (by decide) <| last zy (by omega) pt ?_
      rw [ite_eq_left same]
      have h := (held yes').same zy n8
      rw [i.same zy.ran 0 (by decide), zy.name n9.1 (by decide), show readPubkey _ (AccountView.keyPtr (a 0)) = _ from zy.name n0.1 (by decide), same, ← user'] at h
      exact h
    · rename_i no
      have other : ¬ readPubkey s (a 0 + 8) = readPubkey s (a 5 + 88 + Req.user) := fun e => no (b.trans (decide_eq_true e))
      refine next_load8 <| next_key fun k3 => next_acc_same i zy.ran (by decide) <| last zy (by omega) pt ?_
      rw [ite_eq_right other]
      rw [zy.name n8.1 (by decide), zy.byte n5.2 (by decide), zy.name n5.2 (by split <;> decide)] at k3
      exact k3
  split
  · refine next_acc_same i u5.ran (by decide) <| .next fun _ t6 k6 => ?_
    have y := reserved_ok k6 (by have := u5.room; omega)
    exact rest (u5.trans y) (by omega) (party.keep y.ran)
  · exact rest u5 (by omega) party

end PerpUpG0003.LpReturn
