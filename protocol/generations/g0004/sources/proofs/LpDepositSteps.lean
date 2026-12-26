/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The steps of an executed deposit behind the decision how many shares it buys: the counters and the receipt that `recordEnd`
  writes, the move of the cost into the pool's capital, the mint, the payment out of the deposit escrow and the closing. Each step
  names the accounts that it may write; with different keys every other account of the instruction keeps its bytes (`Step`). What
  the steps add up to is the subject of LpDepositValue.lean.
-/
import PerpUpG0004.LpPayees
import PerpUpG0004.LpTokens
import PerpUpG0004.LpRequested

set_option autoImplicit false

namespace PerpUpG0004.LpDepositSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls
open PerpUpG0004.LpRedeemSteps PerpUpG0004.LpPassing PerpUpG0004.LpCancelled PerpUpG0004.LpTerminal
open PerpUpG0004.LpCollected (role held name_at byte_at usable_moved)
open PerpUpG0004.LpCohortSettled (supplyOf)
open PerpUpG0004.LpCreated (Lets)
open PerpUpG0004.LpRedeemed (Roles)
open PerpUpG0004.LpRequested (Apart)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpPayees (Pays paying asset_pays Owes record_noted)
open PerpUpG0004.LpTokens (Exact Placement Alone transfer_moves mint_moves supplyAt)
open PerpUpG0004.CallFrame (Housed Same)

/-! ### The accounts through the steps -/

theorem apart_at {s : SvmState} {arr i j : UInt64} (a : Apart s arr) (li : i.toNat < 21) (lj : j.toNat < 21) (n : i ≠ j)
    (x : ¬ ((i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0) ∨ (i = 14 ∧ j = 20 ∨ i = 20 ∧ j = 14))) : nameOf s arr i ≠ nameOf s arr j := fun e =>
  (a i j li lj n e).elim (fun h => x (.inl h)) fun h => x (.inr h.1)

/-- A state `z` of a run that began in `s`: list, words at `way`, addresses and recorded lengths are as they were. -/
structure Stage (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) (z : SvmState) : Prop where
  input : Input z arr 21
  slots : ∀ j : UInt64, j.toNat < 21 → z.readU64 (arr + 8 * j) = role s arr j
  setting : settingOf z = settingOf s
  housed : Housed room (Roles s arr) z
  names : ∀ j : UInt64, j.toNat < 21 → readPubkey z (role s arr j + 8) = nameOf s arr j
  words : Words z way (role s arr 1) (role s arr 15) (role s arr 14) (role s arr 20)
  token : z.readU64 way = role s arr 11

/-- A step from `z` to `t` that may write the accounts at the positions `js`. Every other account of the instruction whose key is
    none of theirs keeps its bytes. -/
structure Step (k : Nat) (room : UInt64 → Nat) (s : SvmState) (arr way : UInt64) (js : List UInt64) (z t : SvmState) : Prop where
  ran : Ran k z t
  stage : Stage room s arr way t
  same : ∀ j : UInt64, j.toNat < 21 → (∀ i ∈ js, nameOf s arr j ≠ nameOf s arr i) → Same (role s arr j) z t

section
variable {k : Nat} {room : UInt64 → Nat} {s z y t : SvmState} {arr way : UInt64} {js : List UInt64}

theorem Stage.acc (h : Stage room s arr way z) {j : UInt64} (l : j.toNat < 21) : Account (role s arr j) :=
  h.housed.accounts _ ⟨j, l, rfl⟩

theorem Stage.aside (h : Stage room s arr way z) {i j : UInt64} (li : i.toNat < 21) (lj : j.toNat < 21) :
    Aside (role s arr i) (role s arr j) := (h.housed.beside _ _ ⟨i, li, rfl⟩ ⟨j, lj, rfl⟩).1

theorem Stage.top (h : Stage room s arr way z) : z.stackSp.toNat < ACC_MEM_LO.toNat := by
  have := h.words.low; have := h.words.high; omega

theorem Stage.step (h : Stage room s arr way z) (r : Ran k z t)
    (l : Lets room (Roles s arr) (fun y => ∃ j ∈ js, y = role s arr j) z t) (small : ∀ j ∈ js, j.toNat < 21) :
    Step k room s arr way js z t := by
  have w1 := h.words.low; have w2 := h.words.high
  refine ⟨r, ⟨h.input.keep r, fun j lj => (h.input.same r j lj).trans (h.slots j lj), l.setting.trans h.setting, l.housed,
    fun j lj => (l.names _ ⟨j, lj, rfl⟩).trans (h.names j lj), h.words.ran r, (r.r64 w1 (by omega)).trans h.token⟩,
    fun j lj n => ?_⟩
  refine l.spares _ (h.acc lj) (fun y m => h.housed.beside y _ m ⟨j, lj, rfl⟩) fun _ y ⟨i, mi, e⟩ => ?_
  rw [e, h.names j lj, h.names i (small i mi)]
  exact n i mi

/-- The program's order `o`, which names accounts of the instruction, those at `js` as writable. -/
theorem Stage.sent {o : Order} (h : Stage room s arr way z) (sent : Sent k o z t) (small : ∀ j ∈ js, j.toNat < 21)
    (seats : ∀ x ∈ o.accounts, ∃ j : UInt64, j.toNat < 21 ∧ x.1 = role s arr j ∧ (x.2.1 ≠ 0 → j ∈ js)) :
    Step k room s arr way js z t :=
  h.step sent.ran (Lets.sent sent h.housed (fun x m => by obtain ⟨j, l, e, -⟩ := seats x m; exact ⟨j, l, e⟩) fun x m w => by
    obtain ⟨j, -, e, q⟩ := seats x m; exact ⟨j, q w, e⟩) small

theorem Stage.block (h : Stage room s arr way z) : Block z (arr + 8) := LpCohortCalls.block_of h.input (by decide)

theorem Stage.seat (h : Stage room s arr way z) (j : UInt64) (l : j.toNat < 13) : acct z (arr + 8) j = role s arr (j + 1) := by
  rw [acct_role]
  exact h.slots _ (by rw [plus (n := 1) (by simp; omega)]; simp; omega)

theorem Step.word (h : Step k room s arr way js z t) {j o : UInt64} (l : j.toNat < 21)
    (n : ∀ i ∈ js, nameOf s arr j ≠ nameOf s arr i) (small : o.toNat ≤ 4096) :
    t.readU64 (role s arr j + 88 + o) = z.readU64 (role s arr j + 88 + o) := (h.same j l n).word (h.stage.acc l) small
end

/-! ### The counters and the receipt -/

/-- What `recordEnd` leaves in the counters of the pool for a request to deposit `amount`. -/
structure Counted (s t : SvmState) (p amount owedQuote owedShares : UInt64) : Prop where
  pending : (t.readU64 (p + 88 + Pool.pendingDepositQuote)).toNat + amount.toNat =
    (s.readU64 (p + 88 + Pool.pendingDepositQuote)).toNat
  quote : (t.readU64 (p + 88 + Pool.owedQuote)).toNat = (s.readU64 (p + 88 + Pool.owedQuote)).toNat + owedQuote.toNat
  shares : (t.readU64 (p + 88 + Pool.owedShares)).toNat = (s.readU64 (p + 88 + Pool.owedShares)).toNat + owedShares.toNat

theorem record_counted {way p x q m : UInt64} {s t : SvmState} (h : recordEnd way q m s = .ok () t)
    (hp : s.readU64 (way + Way.pool) = p) (hr : s.readU64 (way + Way.request) = x) (ap : Account p) (ax : Account x)
    (d : Aside p x) (n : x ≠ p) (kind : s.readU8 (x + 88 + Req.kind) = 0) :
    Counted s t p (s.readU64 (x + 88 + Req.amount)) q m := by
  have w (v o : UInt64) (l : o.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (p + 88 + o) v).readU64 (x + 88 + Req.amount) =
    y.readU64 (x + 88 + Req.amount) := away_word ap ax d n l (by decide)
  have w8 (v o : UInt64) (l : o.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (p + 88 + o) v).readU8 (x + 88 + Req.kind) =
    y.readU8 (x + 88 + Req.kind) := away_byte ap ax d n l (by decide)
  steps [recordEnd, data_at] at h
  rw [hp, hr] at h
  steps [raise] at h
  obtain ⟨g1, g2, h⟩ := h
  rw [LpModel.held_exact] at g1 g2
  have g1 := of_decide_eq_true g1
  have g2 := of_decide_eq_true g2
  rw [other_word s ap (by decide) (by decide) (by decide)] at g2
  rw [w8 _ _ (by decide), w8 _ _ (by decide), w _ _ (by decide), w _ _ (by decide), kind, ite_eq_left (by decide),
    other_word s ap (by decide) (by decide) (by decide)] at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨least, rfl⟩ := lower_ok l
  rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide)] at least h
  have least := UInt64.le_iff_toNat_le.mp least
  have put {z : SvmState} (c : Counted s z p (s.readU64 (x + 88 + Req.amount)) q m) {z' : SvmState} (e : Same p z z') :
      Counted s z' p (s.readU64 (x + 88 + Req.amount)) q m := by
    refine ⟨?_, ?_, ?_⟩
    · rw [e.word ap (by decide)]; exact c.pending
    · rw [e.word ap (by decide)]; exact c.quote
    · rw [e.word ap (by decide)]; exact c.shares
  have far {z : SvmState} {o v : UInt64} (l : o.toNat ≤ 4096) : Same p z (z.writeU64 (x + 88 + o) v) := fun b k =>
    write_far z ax l (inside_far (aside_symm d) n.symm k)
  have far8 {z : SvmState} {v : UInt8} : Same p z (z.writeU8 (x + 88 + Req.state) v) := fun b k => by
    have e := field_at ax (o := Req.state) (by decide)
    have n11 : (Req.state).toNat = 11 := rfl
    have f := inside_far (aside_symm d) n.symm k
    exact (wrote8 z).mem b (by omega)
  have base : Counted s (((s.writeU64 (p + 88 + Pool.owedQuote) (s.readU64 (p + 88 + Pool.owedQuote) + q)).writeU64
      (p + 88 + Pool.owedShares) (s.readU64 (p + 88 + Pool.owedShares) + m)).writeU64 (p + 88 + Pool.pendingDepositQuote)
        (s.readU64 (p + 88 + Pool.pendingDepositQuote) - s.readU64 (x + 88 + Req.amount))) p (s.readU64 (x + 88 + Req.amount))
        q m := by
    refine ⟨?_, ?_, ?_⟩
    · rw [SvmState.readU64_writeU64_same, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr least)]; omega
    · rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide),
        SvmState.readU64_writeU64_same]
      exact plus g1
    · rw [other_word _ ap (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
      exact plus g2
  split at h
  · steps [store8_ok] at h
    subst h
    exact put base (((far8.trans (far (by decide)))).trans (far (by decide)))
  · obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact base

/-- The step of `recordEnd`: it writes the pool and the request, whose state and receipt are as `record_noted` says. -/
theorem recorded {room : UInt64 → Nat} {s z t : SvmState} {arr way q m : UInt64} (h : Stage room s arr way z)
    (run : recordEnd way q m z = .ok () t) (two : role s arr 14 ≠ role s arr 1)
    (kind : z.readU8 (role s arr 14 + 88 + Req.kind) = 0) : Step 0 room s arr way [1, 14] z t ∧
      Counted z t (role s arr 1) (z.readU64 (role s arr 14 + 88 + Req.amount)) q m ∧
      (q = 0 ∧ m = 0 → t.readU8 (role s arr 14 + 88 + Req.state) = z.readU8 (role s arr 14 + 88 + Req.state)) ∧
      (¬ (q = 0 ∧ m = 0) → Owes t (role s arr 14) (readPubkey z (role s arr 14 + 88 + Req.user)) q m) := by
  have a1 := h.acc (j := 1) (by decide); have a14 := h.acc (j := 14) (by decide)
  have d := h.aside (i := 1) (j := 14) (by decide) (by decide)
  have g := (record_goes (V := fun y => ∃ j ∈ [(1 : UInt64), 14], y = role s arr j) run h.words.pool_ h.words.request_ h.housed
    ⟨1, by decide, rfl⟩ ⟨14, by decide, rfl⟩ ⟨1, by simp, rfl⟩ ⟨14, by simp, rfl⟩ two (by
      rintro y ⟨j, mj, e⟩
      exact ⟨j, small (n := 21) (js := [1, 14]) rfl j mj, e⟩)).1
  exact ⟨h.step g.ran g.lets (small rfl), record_counted run h.words.pool_ h.words.request_ a1 a14 d two kind,
    record_noted run h.words.pool_ h.words.request_ a1 a14 d two⟩

/-! ### The payment and the closing -/

/-- What the last two steps leave, from `y` to `t`: `rest` moves out of the escrow, the request at 14 is closed unless it is a
    receipt, and nothing else happens to the accounts of the instruction. What moves is the Token program's part. -/
structure Finished (s y t : SvmState) (arr rest : UInt64) : Prop where
  same : ∀ j : UInt64, j.toNat < 21 → (∀ i ∈ [(14 : UInt64), 16, 18], nameOf s arr j ≠ nameOf s arr i) → Same (role s arr j) y t
  moved : Exact s.cpiHandler → (held y (role s arr 18)).toNat = (held t (role s arr 18)).toNat + rest.toNat ∧
    (held t (role s arr 16)).toNat = (held y (role s arr 16)).toNat + rest.toNat
  closed : y.readU8 (role s arr 14 + 88 + Req.state) = 0 → ClosedRequest t (role s arr 14)
  stays : y.readU8 (role s arr 14 + 88 + Req.state) ≠ 0 → Same (role s arr 14) y t

/-- An accepted payment that is not zero is one transfer. -/
theorem asset_carried {way token escrow dest mint pool amount : UInt64} {z t : SvmState}
    (h : payAsset way escrow dest mint amount z = .ok () t) (some_ : amount ≠ 0) (ht : z.readU64 way = token)
    (hp : z.readU64 (way + Way.pool) = pool) (stack : 528 ≤ z.stackSp.toNat) (low : z.stackSp.toNat ≤ way.toNat)
    (high : way.toNat + 40 ≤ ACC_MEM_LO.toNat) (a1 : Account escrow) (a2 : Account mint) (a3 : Account dest) (a4 : Account pool) :
    ∃ u, Uses 16 z u ∧ settingOf u = settingOf z ∧ Carried ⟨token, escrow, mint, dest, pool, amount⟩ 512 u t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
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
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  rw [e0, us.r64 (p := way + Way.pool) (by omega) (by omega), us.r64 (p := way) (by omega) (by omega), hp, ht] at b5
  have q := us.room; have q' := us.low
  have spn := congrArg UInt64.toNat sp
  unfold payFromEscrow at b5
  have b6 := past_load b5
  rw [m2, ite_eq_left (by simpa using some_)] at b6
  have c := (transfer_sent b6 (by omega) (by omega) (by omega) a1 (by rw [m1]; exact a2) a3 a4).2
  rw [m1, m2] at c
  exact ⟨z2, us, (setting_ok s2).trans ((setting_ok s1).trans (setting_ok al)), c⟩

section
variable {room : UInt64 → Nat} {s y : SvmState} {arr way amount : UInt64} {person : Pubkey}

theorem finish_runs (h : Stage room s arr way y) (ap : Apart s arr) (alone : role s arr 20 = role s arr 14)
    (token : nameOf s arr 11 = tokenProgram) (stack : 528 ≤ y.stackSp.toNat)
    (good : amount ≠ 0 → Usable s (role s arr 16) (nameOf s arr 10) person) :
    Runs (paying s person ⟨role s arr 11, role s arr 18, role s arr 10, role s arr 16, role s arr 1, amount⟩)
      (fun t => Finished s y t arr amount)
      (payAsset way (role s arr 18) (role s arr 16) (role s arr 10) amount >>= fun _ => closeEnded way) y := by
  have w1 := h.words.low; have w2 := h.words.high; have top := h.top
  have a (j : UInt64) (l : j.toNat < 21) : Account (role s arr j) := h.acc l
  have ne (i j : UInt64) (li : i.toNat < 21) (lj : j.toNat < 21) (n : i ≠ j)
      (x : ¬ ((i = 0 ∧ j = 15 ∨ i = 15 ∧ j = 0) ∨ (i = 14 ∧ j = 20 ∨ i = 20 ∧ j = 14))) := apart_at ap li lj n x
  have pay := asset_pays (s := s) h.token h.words.pool_ stack w1 w2 top (a 18 (by decide)) (a 10 (by decide)) (a 16 (by decide))
    (a 1 (by decide)) good
  rw [← List.append_nil (paying _ _ _)]
  refine .part pay.1 fun _ z ez => .done fun _ t et => ?_
  have goes := paid_goes (room := room) (K := Roles s arr) (V := fun y => ∃ j ∈ [(16 : UInt64), 18], y = role s arr j) ez
    h.words.pool_ stack w1 w2 h.housed ⟨⟨18, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩
    (by rintro y ⟨j, mj, e⟩; exact ⟨j, small (n := 21) (js := [16, 18]) rfl j mj, e⟩)
    (fun _ => ⟨⟨18, by simp, rfl⟩, ⟨16, by simp, rfl⟩⟩) fun _ => by
      rw [h.names 1 (by decide), h.names 18 (by decide), h.names 16 (by decide)]
      exact ⟨ne _ _ (by decide) (by decide) (by decide) (by decide), ne _ _ (by decide) (by decide) (by decide) (by decide)⟩
  have st := h.step goes.ran goes.lets (small rfl)
  have w := st.stage.words
  have shut := ended_ok et w.request_ w.owner_ w.lot_ (a 20 (by decide)) (a 14 (by decide)) (a 15 (by decide))
    (h.aside (by decide) (by decide)) (h.aside (by decide) (by decide)) (h.aside (by decide) (by decide))
  have r14 : Same (role s arr 14) y z := st.same 14 (by decide) fun i m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact ne _ _ (by decide) (by decide) (by decide) (by decide)
  have b14 : z.readU8 (role s arr 14 + 88 + Req.state) = y.readU8 (role s arr 14 + 88 + Req.state) :=
    byte_at r14 (a 14 (by decide)) (by decide)
  have last (j : UInt64) (l : j.toNat < 21) (n : z.readU8 (role s arr 14 + 88 + Req.state) = 0 → role s arr j ≠ role s arr 14) :
      Same (role s arr j) z t :=
    shut.same (h.aside (by decide) l) (h.aside (by decide) l) (h.aside (by decide) l) (fun q => absurd alone q) n
  have other {i j : UInt64} (n : nameOf s arr i ≠ nameOf s arr j) : role s arr i ≠ role s arr j := fun e =>
    n (by unfold nameOf; rw [e])
  have n16 := other (ne 16 14 (by decide) (by decide) (by decide) (by decide))
  have n18 := other (ne 18 14 (by decide) (by decide) (by decide) (by decide))
  refine ⟨fun j l n => ?_, fun e => ?_, fun q => shut.request_ (b14.trans q), fun q => ?_⟩
  · refine (st.same j l fun i m => n i ?_).trans (last j l fun _ => other (n 14 (by simp)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl <;> simp
  · have h16 : held t (role s arr 16) = held z (role s arr 16) :=
      (last 16 (by decide) fun _ => n16).word (a 16 (by decide)) (by decide)
    have h18 : held t (role s arr 18) = held z (role s arr 18) :=
      (last 18 (by decide) fun _ => n18).word (a 18 (by decide)) (by decide)
    rw [h16, h18]
    by_cases zero : amount = 0
    · have mem := (pay.2 _ _ ez).2 zero
      have keep (j : UInt64) (l : j.toNat < 21) : held z (role s arr j) = held y (role s arr j) :=
        Same.word (fun b k => mem b (by have := (a j l).1; have := k.1; omega)) (a j l) (by decide)
      rw [keep 16 (by decide), keep 18 (by decide), zero]
      exact ⟨rfl, rfl⟩
    · obtain ⟨u, us, set, c⟩ := asset_carried ez zero h.token h.words.pool_ stack w1 w2 (a 18 (by decide)) (a 10 (by decide))
        (a 16 (by decide)) (a 1 (by decide))
      have q := us.low
      have nm (j : UInt64) (l : j.toNat < 21) : readPubkey u (role s arr j + 8) = nameOf s arr j :=
        (us.name (near (a j l) top).1 (by decide)).trans (h.names j l)
      have keep (j : UInt64) (l : j.toNat < 21) : held u (role s arr j) = held y (role s arr j) :=
        us.word (near (a j l) top).2 (by decide)
      have m := transfer_moves (by rw [setting_handler (set.trans h.setting)]; exact e) c (near (a 11 (by decide)) (by omega)).1
        (by omega) ((nm 11 (by decide)).trans token) ⟨by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨a 18 (by decide), a 10 (by decide), a 16 (by decide), a 1 (by decide)⟩, by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
            exact h.aside (by decide) (by decide)⟩ (by
          simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          rw [nm 18 (by decide), nm 10 (by decide), nm 16 (by decide), nm 1 (by decide)]
          refine ⟨?_, ?_, ?_⟩ <;> exact ne _ _ (by decide) (by decide) (by decide) (by decide)) (by
          simp only [Alone, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          rw [nm 16 (by decide), nm 10 (by decide), nm 1 (by decide)]
          refine ⟨?_, ?_⟩ <;> exact ne _ _ (by decide) (by decide) (by decide) (by decide))
      rw [keep 16 (by decide), keep 18 (by decide)] at m
      exact m
  · exact r14.trans (last 14 (by decide) fun q' => absurd (b14.symm.trans q') q)
end

end PerpUpG0004.LpDepositSteps
