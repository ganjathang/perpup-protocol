/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `CancelLpRequest` passes by the locked shares. An accepted run changes counters of the pool, sends the asset of the request to
  one account or leaves it owed, and closes the request, unless it becomes a receipt, and the lot that was reserved for it. The
  program checks that this lot holds no share.
-/
import PerpUpG0004.LpPassing

set_option autoImplicit false

namespace PerpUpG0004.LpCancelled

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeesSettled PerpUpG0004.LpRedeemSteps PerpUpG0004.LpRequestSteps PerpUpG0004.LpPassing
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpRedeemed (Heading heading_of)
open PerpUpG0004.CallRules (KeyApart)
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots Plain)

instance (a : UInt64) : Reads (requireSigned a) := ⟨fun _ _ _ h => (signed_ok.mp h).2⟩
instance (a i : UInt64) : Reads (Wrapper.keyAt a i) := by only_reads [Wrapper.keyAt]
instance (a k e : UInt64) : Reads (requireKey a k e) := by only_reads [requireKey]
instance (a : UInt64) : Reads (requireQuoteMint a) := by only_reads [requireQuoteMint]
instance (a : UInt64) : Reads (requireTokenProgram a) := by only_reads [requireTokenProgram]
instance (a : UInt64) : Reads (Wrapper.requireWritable a) := ⟨fun _ _ _ h => writes_ok h⟩
instance (a n g : UInt64) : Reads (feedRecord a n g) := by only_reads [feedRecord]
instance (e f r : UInt64) : Reads (roundExists e f r) := by only_reads [roundExists]
instance (f c : UInt64) : Reads (publicationInterrupted f c) := by only_reads [publicationInterrupted]
instance (a p r : UInt64) : Reads (checkCancelAsset a p r) := by only_reads [checkCancelAsset]
instance (a n g : UInt64) : Silent (feedRecord a n g) := by silent [feedRecord]
instance (e f r : UInt64) : Silent (roundExists e f r) := by silent [roundExists]
instance (f c : UInt64) : Silent (publicationInterrupted f c) := by silent [publicationInterrupted]
instance (a b : UInt64) : Silent (limitIsArmed a b) := by silent [limitIsArmed]
instance (a p r : UInt64) : Silent (checkCancelAsset a p r) := by silent [checkCancelAsset]
instance (a r : UInt64) (b : Bool) : Silent (checkCancellation a r b) := by silent [checkCancellation]
instance (a g c : UInt64) : Silent (checkCancelAccounts a g c) := by silent [checkCancelAccounts]

/-! ### The checks -/

/-- The accounts and the pool. -/
theorem accounts_ok {arr program count p : UInt64} {s t : SvmState} (h : checkCancelAccounts arr program count s = .ok p t)
    (room : 184 ≤ s.stackSp.toNat) : p = s.readU64 (arr + 8 * 1) + 88 ∧ Uses 184 s t ∧
      IsPool s (s.readU64 (arr + 8 * 1)) program := by
  unfold checkCancelAccounts at h
  have a0 := past_acc h
  obtain ⟨_, _, sg, a1⟩ := bind_ok.mp a0
  obtain rfl := (reads sg).symm
  have a2 := past_writable (past_acc a1)
  have a3 := past_writable (past_acc a2)
  have a4 := past_writable (past_acc a3)
  have a5 := past_writable (past_acc a4)
  have a6 := past_writable (past_acc a5)
  have a7 : (do
      let p ← lpPool (← acc arr 1) program
      requireKey (← acc arr 2) (p + Pool.market) errPosition
      requireKey (← acc arr 3) (p + Pool.feed) errPosition
      requireKey (← acc arr 4) (p + Pool.mintRef) errPosition
      requireTokenProgram (← acc arr 10)
      return p) s = .ok p t := by
    split at a6
    · exact past_writable (past_acc a6)
    · exact a6
  obtain ⟨_, z, pl, b1⟩ := bind_ok.mp (past_acc a7)
  obtain ⟨rfl, u, isPool⟩ := pool_ok pl room
  have b2 := past_key (past_acc b1)
  have b3 := past_key (past_acc b2)
  have b4 := past_key (past_acc b3)
  have b5 := past_token (past_acc b4)
  obtain ⟨rfl, rfl⟩ := pure_ok.mp b5
  exact ⟨rfl, u, isPool⟩

/-- Whether the request may be cancelled is decided with the clock on new stack; nothing else is written. -/
theorem cancellation_uses {arr r : UInt64} {b : Bool} {u : Unit} {s t : SvmState} (h : checkCancellation arr r b s = .ok u t)
    (room : 40 ≤ s.stackSp.toNat) : Uses 40 s t := by
  unfold checkCancellation at h
  obtain ⟨_, _, l1, a1⟩ := bind_ok.mp h
  obtain rfl := (reads l1).symm
  obtain ⟨_, _, l2, a2⟩ := bind_ok.mp a1
  obtain rfl := (reads l2).symm
  obtain ⟨_, _, l3, a3⟩ := bind_ok.mp a2
  obtain rfl := (reads l3).symm
  split at a3
  · rw [(require_ok.mp a3).2]; exact (Uses.refl _).more (by decide)
  · obtain ⟨clock, z, al, a4⟩ := bind_ok.mp a3
    obtain ⟨_, y, ck, a5⟩ := bind_ok.mp a4
    obtain ⟨e, -, us⟩ := alloc_ok al (by decide) room
    have top : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toBitVec.isLt
    have n40 : (40 : UInt64).toNat = 40 := rfl
    unfold readClock at ck
    obtain ⟨_, _, c1, c2⟩ := bind_ok.mp ck
    obtain ⟨_, _, c3, c4⟩ := bind_ok.mp c2
    obtain rfl := (reads c3).symm
    obtain rfl := (reads c4).symm
    have b1 := past_acc a5
    obtain ⟨_, _, f1, b2⟩ := bind_ok.mp b1
    obtain rfl := (reads f1).symm
    have b3 := past_acc b2
    obtain ⟨_, _, f2, b4⟩ := bind_ok.mp b3
    obtain rfl := (reads f2).symm
    obtain ⟨_, _, f3, b5⟩ := bind_ok.mp b4
    obtain rfl := (reads f3).symm
    obtain ⟨_, _, f4, b6⟩ := bind_ok.mp b5
    obtain rfl := (reads f4).symm
    have b7 := (past_require b6).2
    have b8 := past_load (past_load b7)
    obtain ⟨_, _, f5, b9⟩ := bind_ok.mp b8
    obtain rfl := (reads f5).symm
    obtain ⟨_, _, f6, c5⟩ := bind_ok.mp b9
    obtain rfl := (reads f6).symm
    obtain ⟨_, _, f7, c6⟩ := bind_ok.mp c5
    obtain rfl := (reads f7).symm
    rw [(require_ok.mp c6).2]
    exact us.wrote (clock_wrote c1 (by omega)) (by omega)

/-! ### The counters, and the request as a receipt -/

section
variable {k : Nat} {room : UInt64 → Nat} {K V : UInt64 → Prop} {p x : UInt64} {s t u : SvmState}

/-- The program writes into the data of an account that is not the pool, behind the first word. -/
theorem goes_data (housed : Housed room K s) (kp : K p) (kx : K x) (vx : V x) (n : x ≠ p) (ran : Ran 0 s t)
    (e : settingOf t = settingOf s) (far : ∀ a : UInt64, a.toNat < x.toNat + 88 ∨ x.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
    (first : t.readU64 (x + 88) = s.readU64 (x + 88)) :
    Goes 0 room K V p s t :=
  .same ran (Lets.data housed kx vx e far (.inl (.inl first))) (fun a h => far a (inside_far (housed.beside x p kx kp).1 n.symm h))
    (housed.accounts p kp)

/-- **`recordEnd`** writes counters of the pool, and into the request, whose mark stays. -/
theorem record_goes {way q m : UInt64} (h : recordEnd way q m s = .ok () t) (hp : s.readU64 (way + Way.pool) = p)
    (hr : s.readU64 (way + Way.request) = x) (housed : Housed room K s) (kp : K p) (kx : K x) (vp : V p) (vx : V x) (n : x ≠ p)
    (sub : ∀ y, V y → K y) : Goes 0 room K V p s t ∧ t.readU64 (x + 88) = s.readU64 (x + 88) := by
  have ap := housed.accounts p kp
  have ax := housed.accounts x kx
  have d := (housed.beside p x kp kx).1
  have a1 := ap.1; have a2 := ap.2; have b1 := ax.1; have b2 := ax.2
  have zero (z : SvmState) : z.readU64 (x + 88) = z.readU64 (x + 88 + 0) := by rw [UInt64.add_zero]
  /- One write to a counter, and one to the request. -/
  have put {z : SvmState} (g : Goes 0 room K V p s z ∧ z.readU64 (x + 88) = s.readU64 (x + 88)) {o : UInt64} (v : UInt64)
      (l : 560 ≤ o.toNat ∧ o.toNat ≤ 584) : Goes 0 room K V p s (z.writeU64 (p + 88 + o) v) ∧
        (z.writeU64 (p + 88 + o) v).readU64 (x + 88) = s.readU64 (x + 88) :=
    ⟨g.1.trans (.put g.1.lets.housed kp vp (by omega) fun q h => by unfold LpPassing.Kept at h; omega) sub, by
      rw [zero, away_word ap ax d n (by omega) (by decide), ← zero]; exact g.2⟩
  have note {z : SvmState} (g : Goes 0 room K V p s z ∧ z.readU64 (x + 88) = s.readU64 (x + 88)) {o : UInt64} (v : UInt64)
      (l : 8 ≤ o.toNat ∧ o.toNat ≤ 4096) : Goes 0 room K V p s (z.writeU64 (x + 88 + o) v) ∧
        (z.writeU64 (x + 88 + o) v).readU64 (x + 88) = s.readU64 (x + 88) := by
    have f := field_at ax l.2
    have first : (z.writeU64 (x + 88 + o) v).readU64 (x + 88) = z.readU64 (x + 88) := by
      rw [zero, other_word z ax l.2 (by decide) (.inl (by simpa using l.1)), ← zero]
    exact ⟨g.1.trans (goes_data g.1.lets.housed kp kx vx n (((Uses.refl z).ran).wrote (wrote64 z (by omega)) (by omega)) rfl
      (fun a h => write_far z ax l.2 h) first) sub, first.trans g.2⟩
  have mark {z : SvmState} (g : Goes 0 room K V p s z ∧ z.readU64 (x + 88) = s.readU64 (x + 88)) (v : UInt8) :
      Goes 0 room K V p s (z.writeU8 (x + 88 + Req.state) v) ∧
        (z.writeU8 (x + 88 + Req.state) v).readU64 (x + 88) = s.readU64 (x + 88) := by
    have f := field_at ax (o := Req.state) (by decide)
    have n11 : (Req.state).toNat = 11 := rfl
    have e88 := field_at ax (o := 0) (by decide)
    rw [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl] at e88
    have w := wrote8 z (p := x + 88 + Req.state) (v := v)
    exact ⟨g.1.trans (goes_data g.1.lets.housed kp kx vx n (((Uses.refl z).ran).wrote w (by omega)) rfl
      (fun a h => w.mem a (by omega)) (w.r64 (by omega) (by omega))) sub, (w.r64 (by omega) (by omega)).trans g.2⟩
  have start : Goes 0 room K V p s s ∧ s.readU64 (x + 88) = s.readU64 (x + 88) :=
    ⟨.same (Uses.refl s).ran (Lets.low housed rfl fun _ _ => rfl) (Same.refl _ _) ap, rfl⟩
  unfold recordEnd at h
  have h1 := past_load h
  have h2 := past_load h1
  rw [hp, hr] at h2
  obtain ⟨_, z1, r1, h3⟩ := bind_ok.mp h2
  obtain ⟨_, z2, r2, h4⟩ := bind_ok.mp h3
  have raised {f a : UInt64} {y z : SvmState} (r : raise f a y = .ok () z) : ∃ v, z = y.writeU64 f v := by
    steps [raise] at r
    exact ⟨_, r.2⟩
  obtain ⟨v1, rfl⟩ := raised r1
  obtain ⟨v2, rfl⟩ := raised r2
  have g2 := put (put start (o := Pool.owedQuote) v1 (by decide)) (o := Pool.owedShares) v2 (by decide)
  have h5 := past_byte (past_load h4)
  have last {z : SvmState} (g : Goes 0 room K V p s z ∧ z.readU64 (x + 88) = s.readU64 (x + 88))
      (h : (if (q != 0 || m != 0) = true then do
        storeU8 (x + 88) Req.state stateCollectible.toUInt8
        storeU64 (x + 88) Req.owedQuote q
        storeU64 (x + 88) Req.owedShares m
      else pure ()) z = .ok () t) : Goes 0 room K V p s t ∧ t.readU64 (x + 88) = s.readU64 (x + 88) := by
    split at h
    · obtain ⟨_, _, w1, k1⟩ := bind_ok.mp h
      obtain ⟨_, _, w2, k2⟩ := bind_ok.mp k1
      rw [store64_ok.mp k2, store64_ok.mp w2, store8_ok.mp w1]
      exact note (note (mark g _) _ (by decide)) _ (by decide)
    · rw [(pure_ok.mp h).2]; exact g
  split at h5
  · obtain ⟨_, _, l, h6⟩ := bind_ok.mp h5
    obtain ⟨-, rfl⟩ := lower_ok l
    exact last (put g2 (o := Pool.pendingDepositQuote) _ (by decide)) h6
  · obtain ⟨_, _, l, h6⟩ := bind_ok.mp h5
    obtain ⟨-, rfl⟩ := lower_ok l
    exact last (put g2 (o := Pool.pendingRedeemShares) _ (by decide)) h6
end

/-! ### The end of a request

    Every instruction that ends a request does it with the same four functions, and the five words at `way` tell them the
    accounts. The next lemmas are for any of these instructions: `n` is the number of its accounts, the pool is at position 1, and
    `z` is a later state of the run. -/

/-- The words at `way`, but the one for the Token program, and where they lie. -/
structure Words (z : SvmState) (way pool owner request lot : UInt64) : Prop where
  low : z.stackSp.toNat ≤ way.toNat
  high : way.toNat + 40 ≤ ACC_MEM_LO.toNat
  pool_ : z.readU64 (way + Way.pool) = pool
  owner_ : z.readU64 (way + Way.owner) = owner
  request_ : z.readU64 (way + Way.request) = request
  lot_ : z.readU64 (way + Way.lot) = lot

theorem Words.ran {k : Nat} {z t : SvmState} {way p o x l : UInt64} (w : Words z way p o x l) (r : Ran k z t) :
    Words t way p o x l := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := w.low; have h2 := w.high; have h3 := r.low
  have back (q : UInt64) (l : q.toNat ≤ 32) : t.readU64 (way + q) = z.readU64 (way + q) := by
    have e : (way + q).toNat = way.toNat + q.toNat := plus (by omega)
    exact r.r64 (by omega) (by omega)
  exact ⟨by omega, h2, (back _ (by decide)).trans w.pool_, (back _ (by decide)).trans w.owner_,
    (back _ (by decide)).trans w.request_, (back _ (by decide)).trans w.lot_⟩

section
variable {k n : Nat} {room : UInt64 → Nat} {K V W : UInt64 → Prop} {arr way p x o l e d m amount : UInt64} {js : List UInt64}
  {s z t : SvmState}

/-- A stretch that may write only accounts with other keys leaves the mark of a request. -/
theorem Goes.marks (g : Goes k room K W p z t) (housed : Housed room K z) (kx : K x)
    (away : ∀ y, W y → readPubkey z (x + 8) ≠ readPubkey z (y + 8)) : t.readU64 (x + 88) = z.readU64 (x + 88) := by
  have ax := housed.accounts x kx
  have same : Same x z t := g.lets.spares x ax (fun y m => housed.beside y x m kx) fun _ => away
  have r := same.word ax (o := 0) (by decide)
  rwa [UInt64.add_zero] at r

/-- **`payAsset`** is at most one transfer, none for zero. -/
theorem paid_goes {escrow dest mint : UInt64} (h : payAsset way escrow dest mint amount z = .ok () t)
    (hp : z.readU64 (way + Way.pool) = p) (stack : 528 ≤ z.stackSp.toNat) (low : z.stackSp.toNat ≤ way.toNat)
    (high : way.toNat + 40 ≤ ACC_MEM_LO.toNat) (housed : Housed room K z) (j : K escrow ∧ K mint ∧ K dest ∧ K p)
    (sub : ∀ y, V y → K y) (v : amount ≠ 0 → V escrow ∧ V dest) (away : amount ≠ 0 → readPubkey z (p + 8) ≠ readPubkey z
      (escrow + 8) ∧ readPubkey z (p + 8) ≠ readPubkey z (dest + 8)) : Goes 528 room K V p z t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ap := housed.accounts _ j.2.2.2
  unfold payAsset at h
  obtain ⟨args, y0, al, b1⟩ := bind_ok.mp h
  obtain ⟨_, y1, s1, b2⟩ := bind_ok.mp b1
  obtain ⟨_, z2, s2, b3⟩ := bind_ok.mp b2
  obtain ⟨us, sp, ea, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have e2 : z2 = (y0.writeU64 (args + 0) mint).writeU64 (args + 8) amount := by rw [store64_ok.mp s2, store64_ok.mp s1]
  rw [← e2] at us sp m1 m2
  have b4 := past_load b3
  have b5 := past_load b4
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  rw [us.r64 (p := way + Way.pool) (by omega) (by omega), hp] at b5
  have q := us.room; have q' := us.low
  have g1 : Goes 16 room K V p z z2 :=
    .uses us ((setting_ok s2).trans ((setting_ok s1).trans (setting_ok al))) housed (by omega) ap
  have nm {y : UInt64} (i : K y) : readPubkey z2 (y + 8) = readPubkey z (y + 8) := g1.lets.names _ i
  have spn := congrArg UInt64.toNat sp
  exact g1.trans (escrow_goes b5 m1 m2 (by omega) (by omega) (by omega) g1.lets.housed j v (by
    rw [nm j.2.2.2, nm j.1, nm j.2.2.1]; exact away)) sub

/-- **`closeEnded`** behind a stretch that has changed the pool, the request at `x` and the accounts `js`. It closes the lot at
    `l`, unless this is the request again, and the request, unless it is a receipt. -/
theorem ended_passes (i : Input s arr n) (spaced : Spaced room s arr n) (p1 : (1 : UInt64).toNat < n) (lx : x.toNat < n)
    (lo' : o.toNat < n) (ll : l.toNat < n)
    (g : Goes k room (Slots s arr n) (Opens s arr 1 (x :: js)) (role s arr 1) s z)
    (w : Words z way (role s arr 1) (role s arr o) (role s arr x) (role s arr l))
    (mark : z.readU64 (role s arr x + 88) = requestMagic) (run : closeEnded way z = .ok () t)
    (two : role s arr x ≠ role s arr 1) (lot : role s arr l ≠ role s arr x → role s arr l ≠ role s arr 1) :
    (Shut t (role s arr x) ∨ Receipt t (role s arr x)) ∧ (role s arr l ≠ role s arr x → Shut t (role s arr l)) ∧
      Passes s t arr n 1 [x, l] js := by
  have a (j : UInt64) (l : j.toNat < n) : Account (role s arr j) := i.acc j l
  have f := ended_ok run w.request_ w.owner_ w.lot_ (a l ll) (a x lx) (a o lo') (i.apart l o ll lo')
    (i.apart x o lx lo') (i.apart l x ll lx)
  have still (j : UInt64) (lj : j.toNat < n) (n1 : role s arr l ≠ role s arr x → role s arr j ≠ role s arr l)
      (n2 : role s arr j ≠ role s arr x) : Same (role s arr j) z t :=
    f.same (i.apart l j ll lj) (i.apart x j lx lj) (i.apart o j lo' lj) n1 fun _ => n2
  have pool := still 1 p1 (fun q => (lot q).symm) two.symm
  refine ⟨?_, fun q y m => f.lot q y (m.imp id fun m => ⟨m.1, by omega⟩), ⟨g.head.trans (heading_of pool),
    fun q h => (pool.word (a 1 p1) h.small).trans (g.words q h), fun j lj x' y u => ?_, fun U j lj _ fair q => ?_⟩⟩
  · by_cases c : z.readU8 (role s arr x + 88 + Req.state) = 0
    · exact .inl fun y m => f.request_ c y (m.imp id fun m => ⟨m.1, by omega⟩)
    · right
      have same : Same (role s arr x) z t := f.same (i.apart l x ll lx) (i.apart x x lx lx) (i.apart o x lo' lx)
        (fun q => q.symm) fun q => absurd q c
      have r := same.word (a x lx) (o := 0) (by decide)
      rw [UInt64.add_zero] at r
      exact r.trans mark
  · have q (c : UInt64) (m : c ∈ [x, l]) : role s arr j ≠ role s arr c := fun e => y c m (by unfold nameOf; rw [e])
    refine Same.trans (g.lets.spares _ (a j lj) (fun y ⟨j', l', e⟩ => e ▸ spaced j' j l' lj) fun _ y' m => ?_)
      (still j lj (fun _ => q l (by simp)) (q x (by simp)))
    rcases m with rfl | ⟨j', m, rfl⟩
    · exact x'
    · rcases List.mem_cons.mp m with rfl | m
      · exact y _ (by simp)
      · exact u j' m
  · by_cases e2 : role s arr j = role s arr x
    · rw [e2]
      by_cases c : z.readU8 (role s arr x + 88 + Req.state) = 0
      · exact Plain.closed (a x lx) fun y m => f.request_ c y (.inr ⟨m.1, by omega⟩)
      · have same : Same (role s arr x) z t := f.same (i.apart l x ll lx) (i.apart x x lx lx) (i.apart o x lo' lx)
          (fun q => q.symm) fun q => absurd q c
        have r := same.word (a x lx) (o := 0) (by decide)
        rw [UInt64.add_zero] at r
        exact .first (by rw [r, mark]; decide)
    by_cases e1 : role s arr j = role s arr l
    · rw [e1]
      exact Plain.closed (a l ll) fun y m => f.lot (fun e => e2 (e1.trans e)) y (.inr ⟨m.1, by omega⟩)
    · exact (g.lets.plain U _ ⟨j, lj, rfl⟩ id fair q).same (a j lj) (still j lj (fun _ => e1) e2)

theorem ended_slots (p1 : (1 : UInt64).toNat < n) (lx : x.toNat < n) (lj : ∀ j ∈ js, j.toNat < n) :
    ∀ y, Opens s arr 1 (x :: js) y → Slots s arr n y := by
  rintro y (rfl | ⟨j, m, rfl⟩)
  · exact ⟨1, p1, rfl⟩
  · rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, lx, rfl⟩
    · exact ⟨j, lj j m, rfl⟩

/-- **The last payment and the end.** Out of the escrow at `e` goes `amount` to the account at `d`, or nothing. -/
theorem paid_passes (i : Input s arr n) (spaced : Spaced room s arr n) (p1 : (1 : UInt64).toNat < n) (lx : x.toNat < n)
    (lo' : o.toNat < n) (ll : l.toNat < n) (le : e.toNat < n) (ld : d.toNat < n) (lm : m.toNat < n)
    (lj : ∀ j ∈ js, j.toNat < n)
    (g : Goes k room (Slots s arr n) (Opens s arr 1 (x :: js)) (role s arr 1) s z)
    (w : Words z way (role s arr 1) (role s arr o) (role s arr x) (role s arr l))
    (mark : z.readU64 (role s arr x + 88) = requestMagic)
    (run : (payAsset way (role s arr e) (role s arr d) (role s arr m) amount >>= fun _ => closeEnded way) z = .ok () t)
    (stack : 528 ≤ z.stackSp.toNat)
    (two : role s arr x ≠ role s arr 1) (lot : role s arr l ≠ role s arr x → role s arr l ≠ role s arr 1)
    (kp : KeyApart s arr 1 [e, d]) (kr : KeyApart s arr x [e, d]) (sent : amount ≠ 0 → e ∈ js ∧ d ∈ js) :
    (Shut t (role s arr x) ∨ Receipt t (role s arr x)) ∧ (role s arr l ≠ role s arr x → Shut t (role s arr l)) ∧
      Passes s t arr n 1 [x, l] js := by
  have sl (j : UInt64) (l : j.toNat < n) : Slots s arr n (role s arr j) := ⟨j, l, rfl⟩
  obtain ⟨_, z3, pay, ends⟩ := bind_ok.mp run
  have nm (j : UInt64) (l : j.toNat < n) : readPubkey z (role s arr j + 8) = nameOf s arr j := g.lets.names _ (sl j l)
  have pay' := paid_goes (V := fun y => amount ≠ 0 ∧ (y = role s arr e ∨ y = role s arr d)) pay w.pool_ stack w.low
    w.high g.lets.housed ⟨sl e le, sl m lm, sl d ld, sl 1 p1⟩ (by rintro y ⟨-, rfl | rfl⟩ <;> exact sl _ (by assumption))
    (fun c => ⟨⟨c, .inl rfl⟩, ⟨c, .inr rfl⟩⟩) fun _ => by
      rw [nm 1 p1, nm e le, nm d ld]; exact ⟨kp e (by simp), kp d (by simp)⟩
  have mark3 := Goes.marks pay' g.lets.housed (sl x lx) (by
    rintro y ⟨-, rfl | rfl⟩
    · rw [nm x lx, nm e le]; exact kr e (by simp)
    · rw [nm x lx, nm d ld]; exact kr d (by simp))
  have more : Goes 528 room (Slots s arr n) (Opens s arr 1 (x :: js)) (role s arr 1) z z3 := ⟨pay'.ran, pay'.lets.more fun y => by
    rintro ⟨c, rfl | rfl⟩
    · exact .inr ⟨e, .tail _ (sent c).1, rfl⟩
    · exact .inr ⟨d, .tail _ (sent c).2, rfl⟩, pay'.head, pay'.words⟩
  exact ended_passes i spaced p1 lx lo' ll (g.trans more (ended_slots p1 lx lj)) (w.ran more.ran) (mark3.trans mark) ends two lot

/-- **`giveAssetBack`** ends the request: it sends the asset out of the escrow at `e` to the account at `d`, or records that it is
    owed. `pays` puts these two on the list `js` if the account at `d` belongs to the Token program and the owner at `o` controls
    it when the run looks at it; if not, nothing is sent. -/
theorem back_passes (i : Input s arr n) (spaced : Spaced room s arr n) (p1 : (1 : UInt64).toNat < n) (lx : x.toNat < n)
    (lo' : o.toNat < n) (ll : l.toNat < n) (le : e.toNat < n) (ld : d.toNat < n) (lm : m.toNat < n)
    (lj : ∀ j ∈ js, j.toNat < n)
    (g : Goes k room (Slots s arr n) (Opens s arr 1 (x :: js)) (role s arr 1) s z)
    (w : Words z way (role s arr 1) (role s arr o) (role s arr x) (role s arr l))
    (mark : z.readU64 (role s arr x + 88) = requestMagic)
    (run : giveAssetBack way (role s arr e) (role s arr d) (role s arr m) z = .ok () t) (stack : 528 ≤ z.stackSp.toNat)
    (two : role s arr x ≠ role s arr 1) (lot : role s arr l ≠ role s arr x → role s arr l ≠ role s arr 1)
    (kp : KeyApart s arr 1 [e, d]) (kr : KeyApart s arr x [e, d])
    (pays : Purse z (role s arr d) (nameOf s arr o) → e ∈ js ∧ d ∈ js) :
    (Shut t (role s arr x) ∨ Receipt t (role s arr x)) ∧ (role s arr l ≠ role s arr x → Shut t (role s arr l)) ∧
      Passes s t arr n 1 [x, l] js := by
  have sub := ended_slots (s := s) (arr := arr) p1 lx lj
  unfold giveAssetBack at run
  have g4 := past_load run
  rw [w.request_] at g4
  have g5 := past_load g4
  generalize z.readU64 _ = amount at g5
  obtain ⟨owed, _, ow, g6⟩ := bind_ok.mp g5
  obtain ⟨eq, -, good⟩ := owed_ok ow
  rw [eq] at g6
  have g7 := past_byte g6
  have rest : ∃ q r, (do
      recordEnd way q r
      payAsset way (role s arr e) (role s arr d) (role s arr m) (amount - owed)
      closeEnded way) z = .ok () t := by
    split at g7
    · exact ⟨_, _, g7⟩
    · exact ⟨_, _, g7⟩
  obtain ⟨q, r, g8⟩ := rest
  obtain ⟨_, z1, rec', g9⟩ := bind_ok.mp g8
  obtain ⟨r1, mark1⟩ := record_goes (V := Opens s arr 1 (x :: js)) rec' w.pool_ w.request_ g.lets.housed ⟨1, p1, rfl⟩ ⟨x, lx, rfl⟩
    (.inl rfl) (.inr ⟨x, .head _, rfl⟩) two sub
  have q1 := r1.ran.room
  exact paid_passes i spaced p1 lx lo' ll le ld lm lj (g.trans r1 sub) (w.ran r1.ran) (mark1.trans mark) g9 (by omega) two lot kp kr
    fun c => pays (by
      have q := Purse.of (good fun q => c (by rw [q, UInt64.sub_self]))
      rw [w.owner_] at q
      exact ⟨q.1, q.2.trans (g.lets.names _ ⟨o, lo', rfl⟩)⟩)
end

/-! ### The checks, up to the end of the request -/

/-- `Wrapper.cancelLpRequest` up to the end of its checks. It returns the place of the five words, the data of the request, and
    whether the first account is its user. -/
def cancelling (arr program count : UInt64) : SolanaM (UInt64 × UInt64 × Bool) := do
  let p ← checkCancelAccounts arr program count
  let pool ← acc arr 1
  let request ← acc arr 5
  let r ← lpRequest request pool program
  SolanaM.require ((← loadU8 r Req.state).toUInt64 == statePending) errNotPending
  let lotted ← hasLot r
  SolanaM.require (count == (if lotted then 12 else 11)) errAccounts
  requireKey (← acc arr 6) (r + Req.user) errRequest
  checkCancelAsset arr p r
  let way ← stackAlloc Way.block
  storeU64 way Way.token (← acc arr 10)
  storeU64 way Way.pool pool
  storeU64 way Way.owner (← acc arr 6)
  storeU64 way Way.request request
  storeU64 way Way.lot (← acc arr 11)
  if lotted then reservedLot (← acc arr 11) pool r program
  let byOwner ← pubkeyEq (← keyAt arr 0) (r + Req.user)
  checkCancellation arr r byOwner
  return (way, r, byOwner)

theorem either_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β} :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl

/-- What follows the checks in the program is `returnCancelled`. -/
theorem cancel_split (arr program count : UInt64) : cancelLpRequest arr program count =
    cancelling arr program count >>= fun x => returnCancelled arr x.1 x.2.1 x.2.2 := by
  unfold cancelLpRequest cancelling
  simp only [bind_assoc, pure_bind, either_bind]

/-- What the checks have found, in the state `e` in which the asset goes back. The five words at `way` name the accounts. -/
structure Checked (s e : SvmState) (arr program count way : UInt64) : Prop where
  uses : Uses 1024 s e
  setting : settingOf e = settingOf s
  pool : IsPool s (role s arr 1) program
  request : IsRequest s (role s arr 5) (role s arr 1) program
  pending : s.readU8 (role s arr 5 + 88 + Req.state) = 0
  /-- Account 6 has the key of the request's user. -/
  user : nameOf s arr 6 = readPubkey s (role s arr 5 + 88 + Req.user)
  /-- Account 7 has the key of the pool's escrow for the asset, and account 9 that of the mint. -/
  asset : if s.readU8 (role s arr 5 + 88 + Req.kind) = 0 then
      nameOf s arr 7 = readPubkey s (role s arr 1 + 88 + Pool.depositEscrow) ∧ nameOf s arr 9 = quoteMint
    else nameOf s arr 7 = readPubkey s (role s arr 1 + 88 + Pool.shareEscrow) ∧
      nameOf s arr 9 = readPubkey s (role s arr 1 + 88 + Pool.shareMint)
  /-- With twelve accounts the last is a lot that is reserved for the request; it holds no share. -/
  lot : count = 12 → IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program
  low : e.stackSp.toNat ≤ way.toNat
  high : way.toNat + 40 ≤ s.stackSp.toNat
  token : e.readU64 way = role s arr 10
  pool_ : e.readU64 (way + Way.pool) = role s arr 1
  owner : e.readU64 (way + Way.owner) = role s arr 6
  request_ : e.readU64 (way + Way.request) = role s arr 5
  lot_ : e.readU64 (way + Way.lot) = role s arr 11

theorem asset_ok {arr p r : UInt64} {u : Unit} {s t : SvmState} (h : checkCancelAsset arr p r s = .ok u t) :
    if s.readU8 (r + Req.kind) = 0 then readPubkey s (s.readU64 (arr + 8 * 7) + 8) = readPubkey s (p + Pool.depositEscrow) ∧
      readPubkey s (s.readU64 (arr + 8 * 9) + 8) = quoteMint
    else readPubkey s (s.readU64 (arr + 8 * 7) + 8) = readPubkey s (p + Pool.shareEscrow) ∧
      readPubkey s (s.readU64 (arr + 8 * 9) + 8) = readPubkey s (p + Pool.shareMint) := by
  unfold checkCancelAsset at h
  have k := past_byte h
  by_cases z : s.readU8 (r + Req.kind) = 0
  · rw [ite_eq_left (by simpa using z)] at k
    rw [ite_eq_left z]
    obtain ⟨_, _, k1, k2⟩ := bind_ok.mp (past_acc k)
    obtain ⟨k1, e⟩ := key_ok.mp k1
    rw [e] at k2
    exact ⟨k1, (quote_ok.mp (past_acc k2)).1⟩
  · rw [ite_eq_right (by simpa using z)] at k
    rw [ite_eq_right z]
    obtain ⟨_, _, k1, k2⟩ := bind_ok.mp (past_acc k)
    obtain ⟨k1, e⟩ := key_ok.mp k1
    rw [e] at k2
    have k3 := past_acc k2
    obtain ⟨k3, -⟩ := key_ok.mp k3
    exact ⟨k1, k3⟩

theorem cancel_opened {arr program count : UInt64} {x : UInt64 × UInt64 × Bool} {s e : SvmState}
    (h : cancelling arr program count s = .ok x e) (i : Input s arr 12) (own : Near s program) (room : 4096 ≤ s.stackSp.toNat) :
    x.2.1 = role s arr 5 + 88 ∧ Checked s e arr program count x.1 := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 12) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  unfold cancelling at h
  obtain ⟨_, z1, ac, a1⟩ := bind_ok.mp h
  obtain ⟨rfl, u1, isPool⟩ := accounts_ok ac (by omega)
  have q1 := u1.room; have q1' := u1.low
  have a2 := past_acc a1
  rw [i.same u1.ran 1 (by decide)] at a2
  have a3 := past_acc a2
  rw [i.same u1.ran 5 (by decide)] at a3
  obtain ⟨_, z2, rq, a4⟩ := bind_ok.mp a3
  have up {x : UInt64} (n : Near s x) : Near z1 x := ⟨Nat.le_trans q1' n.1, n.2⟩
  obtain ⟨rfl, u2, asks⟩ := request_ok rq (by omega) (up (in' 5 (by decide)).2)
  have u := u1.trans u2
  have q2 := u.room; have q2' := u.low
  have r2 (j : UInt64) (l : j.toNat < 12) : z2.readU64 (arr + 8 * j) = role s arr j := i.same u.ran j l
  obtain ⟨pend, a5⟩ := past_require (past_byte a4)
  have n5 := (in' 5 (by decide)).2
  have n1 := (in' 1 (by decide)).2
  have pending : s.readU8 (role s arr 5 + 88 + Req.state) = 0 := by
    have k := eq_of_beq pend
    rw [u.byte n5 (by decide)] at k
    exact UInt8.toNat_inj.mp (by simpa [statePending] using congrArg UInt64.toNat k)
  obtain ⟨lotted, _, lt, a6⟩ := bind_ok.mp a5
  rw [(lot_asked lt).1] at a6
  obtain ⟨cnt, a7⟩ := past_require a6
  have a7' := past_acc a7
  rw [r2 6 (by decide)] at a7'
  obtain ⟨_, _, uk, a8⟩ := bind_ok.mp a7'
  obtain ⟨uk, uk'⟩ := key_ok.mp uk
  rw [uk'] at a8
  have called (j : UInt64) (l : j.toNat < 12) : readPubkey z2 (role s arr j + 8) = nameOf s arr j :=
    u.name (in' j l).1 (by decide)
  have user : nameOf s arr 6 = readPubkey s (role s arr 5 + 88 + Req.user) :=
    (called 6 (by decide)).symm.trans (uk.trans (u.name n5 (by decide)))
  obtain ⟨_, _, ast, a9⟩ := bind_ok.mp a8
  have asset := asset_ok ast
  rw [reads ast] at a9
  rw [r2 7 (by decide), r2 9 (by decide), called 7 (by decide), called 9 (by decide), u.byte n5 (by decide),
    u.name n1 (by decide), u.name n1 (by decide), u.name n1 (by decide)] at asset
  obtain ⟨way, z3, al, b1⟩ := bind_ok.mp a9
  obtain ⟨ew, sw, us⟩ := alloc_ok al (by decide) (by change 40 ≤ _; omega)
  have n40 : Way.block.toNat = 40 := rfl
  have u3 := u.trans us
  have rc (j : UInt64) (l : j.toNat < 12) : z3.readU64 (arr + 8 * j) = role s arr j := i.same u3.ran j l
  have slot (y : SvmState) (o v j : UInt64) (l : o.toNat ≤ 32) (l' : j.toNat < 12) : (y.writeU64 (way + o) v).readU64
      (arr + 8 * j) =
      y.readU64 (arr + 8 * j) := by
    have e1 : (8 * j).toNat = 8 * j.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (arr + 8 * j).toNat = arr.toNat + 8 * j.toNat := by rw [plus (by omega), e1]
    have e3 : (way + o).toNat = way.toNat + o.toNat := plus (by omega)
    exact (wrote64 y (by omega)).r64 (by omega) (by omega)
  have b2 := past_acc b1
  rw [rc 10 (by decide)] at b2
  obtain ⟨_, _, w1, b3⟩ := bind_ok.mp b2
  obtain rfl := store64_ok.mp w1
  obtain ⟨_, _, w2, b4⟩ := bind_ok.mp b3
  obtain rfl := store64_ok.mp w2
  have b5 := past_acc b4
  rw [slot _ _ _ 6 (by decide) (by decide), slot _ _ _ 6 (by decide) (by decide), rc 6 (by decide)] at b5
  obtain ⟨_, _, w3, b6⟩ := bind_ok.mp b5
  obtain rfl := store64_ok.mp w3
  obtain ⟨_, _, w4, b7⟩ := bind_ok.mp b6
  obtain rfl := store64_ok.mp w4
  have b8 := past_acc b7
  rw [slot _ _ _ 11 (by decide) (by decide), slot _ _ _ 11 (by decide) (by decide), slot _ _ _ 11 (by decide) (by decide),
    slot _ _ _ 11 (by decide) (by decide), rc 11 (by decide)] at b8
  obtain ⟨_, z4, w5, b9⟩ := bind_ok.mp b8
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  rw [e0] at w5
  obtain ⟨wr, m1, m2, m3, m4, m5⟩ := five_words (s := z3) (way := way) (a := role s arr 10) (b := role s arr 1)
    (c := role s arr 6) (d := role s arr 5) (e := role s arr 11) (by omega)
  have e4 := store64_ok.mp w5
  have hs : settingOf z4 = settingOf s := (setting_ok w5).trans <| (setting_ok al).trans <| (setting_ok rq).trans (setting_ok ac)
  rw [show s.readU64 (arr + 8 * 1) = role s arr 1 from rfl, show s.readU64 (arr + 8 * 5) = role s arr 5 from rfl] at e4
  rw [← e4] at wr m1 m2 m3 m4 m5
  have u4 := u3.wrote wr (by omega)
  have q4 := u4.room; have q4' := u4.low
  /- After the lot, `z` holds what the words at `way` say, and the caller's side is decided. -/
  have last {z : SvmState} (uz : Uses 232 z4 z) (hz : settingOf z = settingOf z4) (lot : count = 12 → IsReserved s (role s arr 11)
      (role s arr 1) (role s arr 5 + 88) program) (g : (do
        let byOwner ← pubkeyEq (← keyAt arr 0) (role s arr 5 + 88 + Req.user)
        checkCancellation arr (role s arr 5 + 88) byOwner
        return (way, role s arr 5 + 88, byOwner)) z = .ok x e) :
      x.2.1 = role s arr 5 + 88 ∧ Checked s e arr program count x.1 := by
    obtain ⟨_, _, k1, g1⟩ := bind_ok.mp g
    obtain rfl := (reads k1).symm
    obtain ⟨b, _, k2, g2⟩ := bind_ok.mp g1
    obtain rfl := (reads k2).symm
    obtain ⟨_, e, k3, g3⟩ := bind_ok.mp g2
    obtain ⟨rfl, rfl⟩ := pure_ok.mp g3
    have qz := uz.room; have qz' := uz.low
    have ue := cancellation_uses k3 (by omega)
    have v := uz.trans ue
    have qe := v.room; have qe' := v.low
    have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
    have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
    have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
    have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
    have sp : z4.stackSp = way := wr.sp.trans sw
    have sp' := congrArg UInt64.toNat sp
    have back {q : UInt64} (g : way.toNat ≤ q.toNat) (g' : q.toNat + 8 ≤ way.toNat + 40) : e.readU64 q = z4.readU64 q :=
      v.r64 (by omega) (by omega)
    refine ⟨rfl, ?_⟩
    show Checked s e arr program count way
    exact ⟨(u4.trans v).more (by decide), (setting_ok k3).trans (hz.trans hs), isPool, asks.same u1 (in' 5 (by decide))
      (in' 1 (by decide)).1 own, pending, user, asset, lot, by omega, by omega, (back (by omega) (by omega)).trans m1,
          (back (by omega) (by omega)).trans m2,
      (back (by omega) (by omega)).trans m3, (back (by omega) (by omega)).trans m4, (back (by omega) (by omega)).trans m5⟩
  split at b9
  · have c1 := past_acc b9
    rw [i.same u4.ran 11 (by decide)] at c1
    obtain ⟨_, z5, rl, c2⟩ := bind_ok.mp c1
    obtain ⟨u5, res⟩ := reserved_ok rl (by omega)
    exact last u5 (setting_ok rl) (fun _ => res.same u4 (in' 11 (by decide)) (in' 1 (by decide)).1 (in' 5 (by decide)).2 own) c2
  · rename_i plain
    refine last ((Uses.refl z4).more (by decide)) rfl (fun e => ?_) b9
    rw [ite_eq_right plain, e] at cnt
    exact absurd cnt (by decide)

theorem cancel_checked {arr program count : UInt64} {s t : SvmState} (h : cancelLpRequest arr program count s = .ok () t)
    (i : Input s arr 12) (own : Near s program) (room : 4096 ≤ s.stackSp.toNat) :
    ∃ way e b, Checked s e arr program count way ∧ returnCancelled arr way (role s arr 5 + 88) b e = .ok () t := by
  rw [cancel_split] at h
  obtain ⟨x, e, op, go⟩ := bind_ok.mp h
  obtain ⟨r, c⟩ := cancel_opened op i own room
  exact ⟨x.1, e, x.2.2, c, r ▸ go⟩

/-! ### The end of the request -/

/-- **`CancelLpRequest`** changes counters of the pool, closes the request at position 5 or leaves it as a receipt, closes the
    lot at position 11 if there is one, and writes escrow and destination only if the asset goes out. -/
theorem cancel_pass {arr program count : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 12) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : cancelLpRequest arr program count s = .ok () t) (spaced : Spaced room s arr 12)
    (lens : Lengths room s arr 12) (alone : count ≠ 12 → role s arr 11 = role s arr 5) (kp : KeyApart s arr 1 [7, 8])
    (kr : KeyApart s arr 5 [7, 8]) :
    IsPool s (role s arr 1) program ∧ IsRequest s (role s arr 5) (role s arr 1) program ∧
      (Shut t (role s arr 5) ∨ Receipt t (role s arr 5)) ∧
      (role s arr 11 = role s arr 5 ∨ IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program ∧
        Shut t (role s arr 11)) ∧
      ∃ js, (∀ j ∈ js, j = 7 ∨ j = 8 ∧ Purse s (role s arr 8) (nameOf s arr 6)) ∧ Passes s t arr 12 1 [5, 11] js := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨way, e, b, c, go⟩ := cancel_checked run i own stack
  have two : role s arr 5 ≠ role s arr 1 := fun q => by
    have x := c.request.size
    rw [q, c.pool.2.1] at x
    exact absurd x (by decide)
  have ce := c.uses.room; have ce' := c.uses.low; have w1 := c.low; have w2 := c.high
  have re (j : UInt64) (l : j.toNat < 12) : e.readU64 (arr + 8 * j) = role s arr j := i.same c.uses.ran j l
  unfold returnCancelled at go
  have g1 := past_acc go
  rw [re 8 (by decide)] at g1
  have g2 := past_acc g1
  rw [re 9 (by decide)] at g2
  have g3 : giveAssetBack way (role s arr 7) (role s arr 8) (role s arr 9) e = .ok () t := by
    split at g2
    · obtain ⟨_, _, k1, k2⟩ := bind_ok.mp g2
      obtain rfl := (reads k1).symm
      obtain ⟨_, _, k3, k4⟩ := bind_ok.mp k2
      obtain rfl := (usable_ok k3).1.symm
      have k5 := past_acc (past_require k4).2
      rwa [re 7 (by decide)] at k5
    · have k5 := past_acc (past_key (past_byte g2))
      rwa [re 7 (by decide)] at k5
  let js : List UInt64 := if Purse s (role s arr 8) (nameOf s arr 6) then [7, 8] else []
  have inside (j : UInt64) (m : j ∈ js) : (j = 7 ∨ j = 8) ∧ Purse s (role s arr 8) (nameOf s arr 6) := by
    by_cases z : Purse s (role s arr 8) (nameOf s arr 6)
    · rw [show js = [7, 8] from ite_eq_left z] at m
      exact ⟨by simpa using m, z⟩
    · rw [show js = [] from ite_eq_right z] at m; exact absurd m List.not_mem_nil
  have lotted : role s arr 11 = role s arr 5 ∨ role s arr 11 ≠ role s arr 5 ∧
      IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program := by
    by_cases n : count = 12
    · refine .inr ⟨fun q => ?_, c.lot n⟩
      have x := (c.lot n).size
      rw [q, c.request.size] at x
      exact absurd x (by decide)
    · exact .inl (alone n)
  have p0 : Goes 1024 room (Slots s arr 12) (Opens s arr 1 (5 :: js)) (role s arr 1) s e :=
    .uses c.uses c.setting (housed_slots i spaced lens) top (i.acc 1 (by decide))
  have m5 := c.uses.word (near (i.acc 5 (by decide)) top).2 (o := 0) (by decide)
  rw [UInt64.add_zero] at m5
  obtain ⟨r1, r2, r3⟩ := back_passes i spaced (by decide) (x := 5) (o := 6) (l := 11) (e := 7) (d := 8) (m := 9) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun j m => by rcases (inside j m).1 with rfl | rfl <;> decide) p0
    ⟨w1, by omega, c.pool_, c.owner, c.request_, c.lot_⟩ (m5.trans c.request.mark) g3 (by omega) two (fun n q => by
      rcases lotted with r | ⟨-, r⟩
      · exact n r
      · have x := r.size
        rw [q, c.pool.2.1] at x
        exact absurd x (by decide)) kp kr fun t => by
      rw [show js = [7, 8] from ite_eq_left (t.back c.uses (near (i.acc 8 (by decide)) top))]; simp
  exact ⟨c.pool, c.request, r1, lotted.imp id fun ⟨n, r⟩ => ⟨r, r2 n⟩, js,
    fun j m => (inside j m).1.imp id fun q => ⟨q, (inside j m).2⟩, r3⟩

end PerpUpG0004.LpCancelled
