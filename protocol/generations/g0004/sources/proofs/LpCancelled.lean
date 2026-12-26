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
open PerpUpG0004.CallFrame (Housed Same Spaced Lengths Slots housed_slots)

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

/-- The program writes into the data of an account that is not the pool. -/
theorem goes_data (housed : Housed room K s) (kp : K p) (kx : K x) (vx : V x) (n : x ≠ p) (ran : Ran 0 s t)
    (e : settingOf t = settingOf s) (far : ∀ a : UInt64, a.toNat < x.toNat + 88 ∨ x.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a) :
    Goes 0 room K V p s t :=
  .same ran (Lets.data housed kx vx e far) (fun a h => far a (inside_far (housed.beside x p kx kp).1 n.symm h))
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
    refine ⟨g.1.trans (goes_data g.1.lets.housed kp kx vx n (((Uses.refl z).ran).wrote (wrote64 z (by omega)) (by omega)) rfl
      fun a h => write_far z ax l.2 h) sub, ?_⟩
    rw [zero, other_word z ax l.2 (by decide) (.inl (by simpa using l.1)), ← zero]; exact g.2
  have mark {z : SvmState} (g : Goes 0 room K V p s z ∧ z.readU64 (x + 88) = s.readU64 (x + 88)) (v : UInt8) :
      Goes 0 room K V p s (z.writeU8 (x + 88 + Req.state) v) ∧
        (z.writeU8 (x + 88 + Req.state) v).readU64 (x + 88) = s.readU64 (x + 88) := by
    have f := field_at ax (o := Req.state) (by decide)
    have n11 : (Req.state).toNat = 11 := rfl
    have e88 := field_at ax (o := 0) (by decide)
    rw [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl] at e88
    have w := wrote8 z (p := x + 88 + Req.state) (v := v)
    exact ⟨g.1.trans (goes_data g.1.lets.housed kp kx vx n (((Uses.refl z).ran).wrote w (by omega)) rfl
      fun a h => w.mem a (by omega)) sub, (w.r64 (by omega) (by omega)).trans g.2⟩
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

/-! ### The checks, up to the end of the request -/

/-- What the checks have found, in the state `e` in which the asset goes back. The five words at `way` name the accounts. -/
structure Checked (s e : SvmState) (arr program count way : UInt64) : Prop where
  uses : Uses 1024 s e
  setting : settingOf e = settingOf s
  pool : IsPool s (role s arr 1) program
  request : IsRequest s (role s arr 5) (role s arr 1) program
  /-- With twelve accounts the last is a lot that is reserved for the request; it holds no share. -/
  lot : count = 12 → IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program
  low : e.stackSp.toNat ≤ way.toNat
  high : way.toNat + 40 ≤ s.stackSp.toNat
  token : e.readU64 way = role s arr 10
  pool_ : e.readU64 (way + Way.pool) = role s arr 1
  owner : e.readU64 (way + Way.owner) = role s arr 6
  request_ : e.readU64 (way + Way.request) = role s arr 5
  lot_ : e.readU64 (way + Way.lot) = role s arr 11

theorem cancel_checked {arr program count : UInt64} {s t : SvmState} (h : cancelLpRequest arr program count s = .ok () t)
    (i : Input s arr 12) (own : Near s program) (room : 4096 ≤ s.stackSp.toNat) :
    ∃ way e b, Checked s e arr program count way ∧ returnCancelled arr way (role s arr 5 + 88) b e = .ok () t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have in' (k : UInt64) (l : k.toNat < 12) : Near s (role s arr k) ∧ Near s (role s arr k + 88) := near (i.acc k l) top
  unfold cancelLpRequest at h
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
  have a5 := (past_require (past_byte a4)).2
  obtain ⟨lotted, _, lt, a6⟩ := bind_ok.mp a5
  obtain ⟨rfl, -⟩ := lot_asked lt
  obtain ⟨cnt, a7⟩ := past_require a6
  have a8 := past_key (past_acc a7)
  obtain ⟨_, _, ast, a9⟩ := bind_ok.mp a8
  obtain rfl := (reads ast).symm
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
        returnCancelled arr way (role s arr 5 + 88) byOwner) z = .ok () t) :
      ∃ way e b, Checked s e arr program count way ∧ returnCancelled arr way (role s arr 5 + 88) b e = .ok () t := by
    obtain ⟨_, _, k1, g1⟩ := bind_ok.mp g
    obtain rfl := (reads k1).symm
    obtain ⟨b, _, k2, g2⟩ := bind_ok.mp g1
    obtain rfl := (reads k2).symm
    obtain ⟨_, e, k3, g3⟩ := bind_ok.mp g2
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
    exact ⟨way, e, b, ⟨(u4.trans v).more (by decide), (setting_ok k3).trans (hz.trans hs), isPool, asks.same u1 (in' 5 (by decide))
      (in' 1 (by decide)).1 own, lot, by omega, by omega, (back (by omega) (by omega)).trans m1,
          (back (by omega) (by omega)).trans m2,
      (back (by omega) (by omega)).trans m3, (back (by omega) (by omega)).trans m4, (back (by omega) (by omega)).trans m5⟩, g3⟩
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

/-! ### The end of the request -/

/-- **`CancelLpRequest`** changes counters of the pool, closes the request at position 5 or leaves it as a receipt, closes the
    lot at
    position 11 if there is one, and writes escrow and destination only if the asset goes out. -/
theorem cancel_pass {arr program count : UInt64} {s t : SvmState} {room : UInt64 → Nat} (i : Input s arr 12) (own : Near s program)
    (stack : 4096 ≤ s.stackSp.toNat) (run : cancelLpRequest arr program count s = .ok () t) (spaced : Spaced room s arr 12)
    (lens : Lengths room s arr 12) (alone : count ≠ 12 → role s arr 11 = role s arr 5) (kp : KeyApart s arr 1 [7, 8])
    (kr : KeyApart s arr 5 [7, 8]) :
    IsPool s (role s arr 1) program ∧ IsRequest s (role s arr 5) (role s arr 1) program ∧
      (Shut t (role s arr 5) ∨ Receipt t (role s arr 5)) ∧
      (role s arr 11 = role s arr 5 ∨ IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program ∧
        Shut t (role s arr 11)) ∧
      ∃ js, (∀ j ∈ js, j = 7 ∨ j = 8 ∧ readPubkey s (role s arr 8 + 40) = tokenProgram) ∧ Passes s t arr 12 1 [5, 11] js := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have a (j : UInt64) (l : j.toNat < 12) : Account (role s arr j) := i.acc j l
  have sl (j : UInt64) (l : j.toNat < 12) : Slots s arr 12 (role s arr j) := ⟨j, l, rfl⟩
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
  unfold giveAssetBack at g3
  have g4 := past_load g3
  rw [c.request_] at g4
  have g5 := past_load g4
  generalize e.readU64 _ = amount at g5
  obtain ⟨owed, _, ow, g6⟩ := bind_ok.mp g5
  obtain ⟨eq, -, good⟩ := owed_ok ow
  rw [eq] at g6
  have g7 := past_byte g6
  have rest : ∃ q m, (do
      recordEnd way q m
      payAsset way (role s arr 7) (role s arr 8) (role s arr 9) (amount - owed)
      closeEnded way) e = .ok () t := by
    split at g7
    · exact ⟨_, _, g7⟩
    · exact ⟨_, _, g7⟩
  obtain ⟨q, m, g8⟩ := rest
  obtain ⟨_, z1, rec', g9⟩ := bind_ok.mp g8
  obtain ⟨_, z3, pay, ends⟩ := bind_ok.mp g9
  let js : List UInt64 := if amount - owed = 0 then [] else [7, 8]
  let V := Opens s arr 1 (5 :: js)
  have some' (n : amount - owed ≠ 0) : js = [7, 8] := ite_eq_right n
  have inside (j : UInt64) (m : j ∈ js) : j = 7 ∨ j = 8 ∧ amount - owed ≠ 0 := by
    by_cases z : amount - owed = 0
    · rw [show js = [] from ite_eq_left z] at m; exact absurd m List.not_mem_nil
    · rw [some' z] at m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      exact m.imp id fun h => ⟨h, z⟩
  have sub : ∀ y, V y → Slots s arr 12 y := by
    rintro y (rfl | ⟨j, m, rfl⟩)
    · exact sl 1 (by decide)
    · refine sl j ?_
      rcases List.mem_cons.mp m with rfl | m
      · decide
      · rcases inside j m with rfl | ⟨rfl, -⟩ <;> decide
  have v5 : V (role s arr 5) := .inr ⟨5, .head _, rfl⟩
  have p0 : Goes 1024 room (Slots s arr 12) V (role s arr 1) s e :=
    .uses c.uses c.setting (housed_slots i spaced lens) top (a 1 (by decide))
  obtain ⟨p1, mark1⟩ := record_goes (V := V) rec' c.pool_ c.request_ p0.lets.housed (sl 1 (by decide)) (sl 5 (by decide))
      (.inl rfl) v5
    two sub
  unfold payAsset at pay
  obtain ⟨args, y0, al, b1⟩ := bind_ok.mp pay
  obtain ⟨_, y1, s1, b2⟩ := bind_ok.mp b1
  obtain ⟨_, z2, s2, b3⟩ := bind_ok.mp b2
  have r1 := p1.ran.room; have r1' := p1.ran.low
  obtain ⟨us, sp, ea, m1, m2⟩ := prepared (mint := role s arr 9) (amount := amount - owed) al (by omega)
  have e2 : z2 = (y0.writeU64 (args + 0) (role s arr 9)).writeU64 (args + 8) (amount - owed) := by
    rw [store64_ok.mp s2, store64_ok.mp s1]
  rw [← e2] at us sp m1 m2
  have b4 := past_load b3
  have b5 := past_load b4
  have p2 := (p0.trans p1 sub).trans (.uses us ((setting_ok s2).trans ((setting_ok s1).trans (setting_ok al))) p1.lets.housed
    (by omega) (a 1 (by decide))) sub
  have r2 := p2.ran.room; have r2' := p2.ran.low
  have spn := congrArg UInt64.toNat sp
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  have o16 : (way + Way.owner).toNat = way.toNat + 16 := plus (n := 16) (by simp; omega)
  have o24 : (way + Way.request).toNat = way.toNat + 24 := plus (n := 24) (by simp; omega)
  have o32 : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  have k2 := p1.ran.trans us.ran
  have back2 {q : UInt64} (g : way.toNat ≤ q.toNat) (g' : q.toNat + 8 ≤ way.toNat + 40) : z2.readU64 q = e.readU64 q :=
    k2.r64 (by omega) (by omega)
  rw [e0, (back2 (q := way) (by omega) (by omega)).trans c.token, (back2 (by omega) (by omega)).trans c.pool_] at b5
  have nm (j : UInt64) (l : j.toNat < 12) : readPubkey z2 (role s arr j + 8) = nameOf s arr j := p2.lets.names _ (sl j l)
  have p3 := escrow_goes (V := fun y => amount - owed ≠ 0 ∧ (y = role s arr 7 ∨ y = role s arr 8)) b5 m1 m2 (by omega) (by omega)
    (by omega) p2.lets.housed ⟨sl 7 (by decide), sl 9 (by decide), sl 8 (by decide), sl 1 (by decide)⟩
    (fun n => ⟨⟨n, .inl rfl⟩, ⟨n, .inr rfl⟩⟩) fun _ => by
      rw [nm 1 (by decide), nm 7 (by decide), nm 8 (by decide)]
      exact ⟨kp 7 (by simp), kp 8 (by simp)⟩
  have four : Same (role s arr 5) z2 z3 := p3.lets.spares _ (a 5 (by decide))
    (fun y ⟨j, l, e⟩ => e ▸ spaced j 5 l (by decide)) fun _ y ⟨_, m⟩ => by
      rcases m with rfl | rfl
      · rw [nm 5 (by decide), nm 7 (by decide)]; exact kr 7 (by simp)
      · rw [nm 5 (by decide), nm 8 (by decide)]; exact kr 8 (by simp)
  have more : Goes 512 room (Slots s arr 12) V (role s arr 1) z2 z3 := ⟨p3.ran, p3.lets.more fun y ⟨n, m⟩ => by
    rcases m with rfl | rfl
    · exact .inr ⟨7, .tail _ (by rw [some' n]; exact .head _), rfl⟩
    · exact .inr ⟨8, .tail _ (by rw [some' n]; exact .tail _ (.head _)), rfl⟩, p3.head, p3.words⟩
  have p4 := p2.trans more sub
  have r4 := p4.ran.room; have r4' := p4.ran.low
  have back3 {q : UInt64} (g : way.toNat ≤ q.toNat) (g' : q.toNat + 8 ≤ way.toNat + 40) : z3.readU64 q = e.readU64 q :=
    (p3.ran.r64 (by omega) (by omega)).trans (back2 g g')
  have f := ended_ok ends ((back3 (by omega) (by omega)).trans c.request_) ((back3 (by omega) (by omega)).trans c.owner)
    ((back3 (by omega) (by omega)).trans c.lot_) (a 11 (by decide)) (a 5 (by decide)) (a 6 (by decide))
    (i.apart 11 6 (by decide) (by decide)) (i.apart 5 6 (by decide) (by decide)) (i.apart 11 5 (by decide) (by decide))
  have lotted : role s arr 11 = role s arr 5 ∨ role s arr 11 ≠ role s arr 5 ∧
      IsReserved s (role s arr 11) (role s arr 1) (role s arr 5 + 88) program := by
    by_cases n : count = 12
    · refine .inr ⟨fun q => ?_, c.lot n⟩
      have x := (c.lot n).size
      rw [q, c.request.size] at x
      exact absurd x (by decide)
    · exact .inl (alone n)
  have still (j : UInt64) (l : j.toNat < 12) (n1 : role s arr 11 ≠ role s arr 5 → role s arr j ≠ role s arr 11)
      (n2 : role s arr j ≠ role s arr 5) : Same (role s arr j) z3 t :=
    f.same (i.apart 11 j (by decide) l) (i.apart 5 j (by decide) l) (i.apart 6 j (by decide) l) n1 fun _ => n2
  have pool := still 1 (by decide) (fun n q => by
    rcases lotted with r | ⟨-, r⟩
    · exact n r
    · have x := r.size
      rw [← q, c.pool.2.1] at x
      exact absurd x (by decide)) two.symm
  refine ⟨c.pool, c.request, ?_, ?_, js, fun j m => ?_, ⟨p4.head.trans (heading_of pool),
    fun q h => (pool.word (a 1 (by decide)) h.small).trans (p4.words q h), fun j l x y w => ?_⟩⟩
  · by_cases z : z3.readU8 (role s arr 5 + 88 + Req.state) = 0
    · exact .inl fun y l => f.request_ z y (l.imp id fun l => ⟨l.1, by omega⟩)
    · right
      have k : Same (role s arr 5) z3 t := f.same (i.apart 11 5 (by decide) (by decide)) (i.apart 5 5 (by decide) (by decide))
        (i.apart 6 5 (by decide) (by decide)) (fun n => n.symm) fun q => absurd q z
      have zero (x : SvmState) : x.readU64 (role s arr 5 + 88) = x.readU64 (role s arr 5 + 88 + 0) := by rw [UInt64.add_zero]
      have n5 := (near (a 5 (by decide)) top).2
      show t.readU64 (role s arr 5 + 88) = requestMagic
      rw [zero t, k.word (a 5 (by decide)) (by decide), four.word (a 5 (by decide)) (by decide),
        us.word ⟨by have := n5.1; omega, n5.2⟩ (by decide), ← zero, mark1, zero e, c.uses.word n5 (by decide), ← zero]
      exact c.request.mark
  · exact lotted.imp id fun ⟨n, r⟩ => ⟨r, fun y l => f.lot n y (l.imp id fun l => ⟨l.1, by omega⟩)⟩
  · refine (inside j m).imp id fun ⟨q, n⟩ => ⟨q, ?_⟩
    have n8 := (near (a 8 (by decide)) top).1
    exact (c.uses.name n8 (by decide)).symm.trans (good fun q => n (by rw [q, UInt64.sub_self])).1
  · have n (k : UInt64) (m : k ∈ [(5 : UInt64), 11]) : role s arr j ≠ role s arr k := fun q => y k m (by unfold nameOf; rw [q])
    refine Same.trans (p4.lets.spares _ (a j l) (fun y ⟨j', l', q⟩ => q ▸ spaced j' j l' l) fun _ y' m => ?_)
      (still j l (fun _ => n 11 (by simp)) (n 5 (by simp)))
    rcases m with rfl | ⟨j', m, rfl⟩
    · exact x
    · rcases List.mem_cons.mp m with rfl | m
      · exact y 5 (by simp)
      · exact w j' m

end PerpUpG0004.LpCancelled
