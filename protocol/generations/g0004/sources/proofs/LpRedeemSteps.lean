/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The parts of `Wrapper.redeem`: the order that burns the shares, the words that the program itself writes before it, and the
  closing of the lot and of the request behind the last order. Nothing is assumed about what a called program writes.
-/
import PerpUpG0004.LpCohortStages
import PerpUpG0004.Wrapper.LpExecute

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCohortCalls PerpUpG0004.LpCohortStages
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.CallFrame (Same)

instance (w d m a : UInt64) : Silent (owedTo w d m a) := by silent [owedTo]
instance (a w l : UInt64) : Silent (lockShares a w l) := by silent [lockShares]
instance (w q h : UInt64) : Silent (recordEnd w q h) := by silent [recordEnd]
instance (a d : UInt64) : Silent (closeRequest a d) := by silent [closeRequest]
instance (w : UInt64) : Silent (closeEnded w) := by silent [closeEnded]

/-! ### The burn and the mint -/

/-- The order to the Token program to burn `amount` shares (8) out of `tokens`. It names the pool as signer. -/
def burns (P : UInt64 → UInt64) (tokens amount : UInt64) : Order where
  program := P Blk.token
  accounts := [(tokens, 1, 0), (P Blk.shareMint, 1, 0), (P Blk.pool, 0, 1)]
  op := 8
  amount := some amount

theorem burns_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 13 → P i = Q i) (tokens amount : UInt64) :
    burns P tokens amount = burns Q tokens amount := by
  simp only [burns]
  rw [h Blk.token (by decide), h Blk.shareMint (by decide), h Blk.pool (by decide)]

/-- The order to mint `amount` shares (7) into `tokens`. It names the pool as signer. -/
def mints (P : UInt64 → UInt64) (tokens amount : UInt64) : Order where
  program := P Blk.token
  accounts := [(P Blk.shareMint, 1, 0), (tokens, 1, 0), (P Blk.pool, 0, 1)]
  op := 7
  amount := some amount

/-- The order of `changeShares`. Its opcode is `op`, reduced to a byte. The share mint comes before `tokens` if `op` is 7, and after
    it otherwise. So it is `mints` for 7 and `burns` for 8, the two that the Wrapper uses. -/
def changes (P : UInt64 → UInt64) (tokens op amount : UInt64) : Order where
  program := P Blk.token
  accounts := [(if op == 7 then P Blk.shareMint else tokens, 1, 0), (if op == 7 then tokens else P Blk.shareMint, 1, 0),
    (P Blk.pool, 0, 1)]
  op := op.toUInt8
  amount := some amount

/-- **A change of the shares** is one order to the Token program, for exactly this amount. An accepted run keeps the call. -/
theorem change_called {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (mint :
    Account (acct s block Blk.shareMint))
    (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (changes (acct s block) tokens op amount)] (fun t => Sent 416 (changes (acct s block) tokens op amount) s t ∧
      Called (changes (acct s block) tokens op amount) 416 s t) (changeShares block tokens op amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold changeShares
  refine .next fun buf s0 al => .next fun _ _ a1 => .next fun _ _ a2 => .next fun _ s1 k1 => .next fun _ s2 k2 =>
    .next fun _ s3 k3 => .next fun _ _ d1 =>
    .next fun _ _ d2 => .next fun _ _ k4 => .next fun _ s4 k5 => .next fun sg u k6 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (416 : UInt64).toNat = 416 := rfl
  have handled : settingOf u = settingOf s := (setting_ok k6).trans <| (setting_ok k5).trans <| (setting_ok k4).trans <|
    (setting_ok d2).trans <|
    (setting_ok d1).trans <| (setting_ok k3).trans <| (setting_ok k2).trans <| (setting_ok k1).trans <| (setting_ok a2).trans <|
      (setting_ok a1).trans (setting_ok al)
  obtain ⟨rfl, q1⟩ := acc_ok.mp a1
  obtain rfl := q1.symm
  obtain ⟨rfl, q2⟩ := acc_ok.mp a2
  obtain rfl := q2.symm
  steps [entry] at k1
  steps [entry] at k2
  steps [entry] at k3
  obtain ⟨_, _, m1, i1⟩ := k1
  obtain ⟨_, _, m2, i2⟩ := k2
  obtain ⟨_, _, m3, i3⟩ := k3
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  steps [keyAt, acc_ok] at k4
  obtain ⟨rfl, rfl⟩ := k4
  have z : buf.toNat + 256 < 2 ^ 64 := by omega
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 13) :
    v.readU64 (block + 8 * i) = acct s block i := by
    have e := slot h2 k
    exact (f.word (by omega) (by omega)).trans (b.same us.ran k)
  have f1 := (Filled.start (b := buf) (i := 88) (n := 256) (s := s0)).add (c := 0) m1 i1
    (by rw [b.same us.ran (by decide)]) rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (by rw [b.same us.ran (by decide)]) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (b.same us.ran (by decide)) rfl (by decide) z
  have e1 := slot h2 (i := Blk.token) (by decide)
  have e0 : (Blk.token).toNat = 10 := rfl
  have e2 : (buf + 256).toNat = buf.toNat + 256 := plus (n := 256) (by simp; omega)
  have e3 : (buf + 257).toNat = buf.toNat + 257 := plus (n := 257) (by simp; omega)
  have e4 : (buf + 272).toNat = buf.toNat + 272 := plus (n := 272) (by simp; omega)
  rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), word f3 _ (by decide)] at k5
  have w := signs_ok k6 (by omega)
  rw [e4] at w
  have high : ∀ a ∈ (changes (acct s block) tokens op amount).accounts, Account a.1 := by
    intro a m
    simp only [changes, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · dsimp only; split <;> assumption
    · dsimp only; split <;> assumption
    · exact b.acc _ (by decide)
  have len : (changes (acct s block) tokens op amount).accounts.length = 3 := rfl
  exact sends_called (by omega) handled high ⟨(ordered_as (d1 := 257) (k := 3) (p := 272) (c' :=
    Placed (changes (acct s block) tokens op amount)) us e (by omega) f3 k5 w len (by decide) high fun _ _ _ p => p).1,
    (ordered_called (d1 := 257) (k := 3) (p := 272) us e (by omega) f3 k5 w len (by decide) high).2⟩

theorem change_runs {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (mint :
    Account (acct s block Blk.shareMint))
    (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (changes (acct s block) tokens op amount)] (Sent 416 (changes (acct s block) tokens op amount) s)
      (changeShares block tokens op amount) s :=
  have k := change_called (op := op) (amount := amount) b g mint room
  ⟨k.1, fun a t run => (k.2 a t run).1⟩

/-- **The burn of shares** is one order to the Token program, for exactly this amount out of this token account. -/
theorem burn_runs {block tokens amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (mint :
    Account (acct s block Blk.shareMint))
    (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (burns (acct s block) tokens amount)] (Sent 416 (burns (acct s block) tokens amount) s)
      (changeShares block tokens 8 amount) s := change_runs (op := 8) b g mint room

/-- **The mint of shares** is one order to the Token program, for exactly this amount into this token account. -/
theorem mint_runs {block tokens amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (mint :
    Account (acct s block Blk.shareMint))
    (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (mints (acct s block) tokens amount)] (Sent 416 (mints (acct s block) tokens amount) s)
      (changeShares block tokens 7 amount) s := change_runs (op := 7) b g mint room

/-! ### Words of accounts, and words of the stack in use -/

section
variable {s : SvmState} {x y o q v p : UInt64}

/-- A write into the data of one account leaves the words of another. -/
theorem away_word (ax : Account x) (ay : Account y) (d : Aside x y) (n : y ≠ x) (l : o.toNat ≤ 4096) (m : q.toNat ≤ 4096) :
    (s.writeU64 (x + 88 + o) v).readU64 (y + 88 + q) = s.readU64 (y + 88 + q) :=
  Same.word (s := s) (fun _ h => write_far s ax l (inside_far d n h)) ay m

theorem away_byte (ax : Account x) (ay : Account y) (d : Aside x y) (n : y ≠ x) (l : o.toNat ≤ 4096) (m : q.toNat ≤ 4096) :
    (s.writeU64 (x + 88 + o) v).readU8 (y + 88 + q) = s.readU8 (y + 88 + q) :=
  LpCollected.byte_at (s := s) (fun _ h => write_far s ax l (inside_far d n h)) ay m

/-- It leaves the words of the stack. -/
theorem low_word (ax : Account x) (l : o.toNat ≤ 4096) (h : p.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    (s.writeU64 (x + 88 + o) v).readU64 p = s.readU64 p := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have x1 := ax.1
  exact read64_same (by omega) fun a _ _ => write_far s ax l (.inl (by omega))

/-- A write into the stack leaves the words of accounts. -/
theorem high_word (ay : Account y) (h : p.toNat + 8 ≤ ACC_MEM_LO.toNat) (m : q.toNat ≤ 4096) : (s.writeU64 p v).readU64
    (y + 88 + q) = s.readU64 (y + 88 + q) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have f := field_high ay m
  exact (wrote64 s (by omega)).r64 (by omega) (by omega)

theorem high_byte (ay : Account y) (h : p.toNat + 8 ≤ ACC_MEM_LO.toNat) (m : q.toNat ≤ 4096) : (s.writeU64 p v).readU8
    (y + 88 + q) = s.readU8 (y + 88 + q) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have f := field_high ay m
  exact (wrote64 s (by omega)).mem _ (by omega)
end

/-! ### The words that the program writes -/

theorem data_at (a : UInt64) : AccountView.dataPtr a = a + 88 := rfl

/-- The five words at `way` name accounts of the instruction whose list is at `arr`: Token program 11, pool 1, owner 15, request
    14 and lot 20. They lie in the used stack below the list. -/
structure Party (s : SvmState) (arr way : UInt64) : Prop where
  low : s.stackSp.toNat ≤ way.toNat
  high : way.toNat + 40 ≤ arr.toNat
  token : s.readU64 way = role s arr 11
  pool : s.readU64 (way + Way.pool) = role s arr 1
  owner : s.readU64 (way + Way.owner) = role s arr 15
  request : s.readU64 (way + Way.request) = role s arr 14
  lot : s.readU64 (way + Way.lot) = role s arr 20

/-- What of `amount` stays owed: nothing if the destination can take it, otherwise all of it. -/
theorem owed_ok {way dest mint amount owed : UInt64} {s t : SvmState} (h : owedTo way dest mint amount s = .ok owed t) :
    t = s ∧ (owed = 0 ∨ owed = amount) ∧ (owed ≠ amount → Usable s dest (readPubkey s (mint + 8))
      (readPubkey s (s.readU64 (way + Way.owner) + 8))) := by
  unfold owedTo at h
  split at h
  · rename_i z
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, .inl rfl, fun n => absurd (eq_of_beq z).symm n⟩
  · obtain ⟨_, _, l, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := load64_ok.mp l
    obtain ⟨ok, _, k, h⟩ := bind_ok.mp h
    obtain ⟨rfl, good⟩ := usable_ok k
    cases ok with
    | true =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, .inl rfl, fun _ => good rfl⟩
    | false =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, .inr rfl, fun n => absurd rfl n⟩

/-- `s` with the words that `lockShares` writes. -/
def lockedAs (s : SvmState) (lot pool request way lock : UInt64) : SvmState :=
  ((((s.writeU64 (lot + 88 + Lot.epoch) (s.readU64 (pool + 88 + Pool.lockEpoch))).writeU64 (lot + 88 + Lot.start)
    (s.readU64 (pool + 88 + Pool.lockedShares))).writeU64
    (lot + 88 + Lot.lock) lock).writeU64 (pool + 88 + Pool.lockedShares)
      (s.readU64 (pool + 88 + Pool.lockedShares) + lock)).writeU64 (way + Way.lot) request

theorem lock_ok {arr way lock lot pool request : UInt64} {u : Unit} {s t : SvmState} (h : lockShares arr way lock s = .ok u t) (hl :
    s.readU64 (way + Way.lot) = lot)
    (hp : s.readU64 (arr + 8 * 1) = pool) (hr : s.readU64 (arr + 8 * 14) = request) (top : arr.toNat + 168 ≤ ACC_MEM_LO.toNat)
    (al : Account lot) (ap : Account pool) (d : Aside lot pool) (n : lot ≠ pool) :
    (s.readU64 (pool + 88 + Pool.lockedShares)).toNat + lock.toNat < 2 ^ 64 ∧ t = lockedAs s lot pool request way lock := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [lockShares, dataAt, acc_ok, raise, data_at] at h
  obtain ⟨good, rfl⟩ := h
  have e14 : (arr + 8 * 14).toNat = arr.toNat + 112 := by rw [plus (by simp; omega)]; rfl
  have w (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (lot + 88 + m) v).readU64
    (pool + 88 + Pool.lockedShares) = y.readU64 (pool + 88 + Pool.lockedShares) :=
    away_word al ap d (Ne.symm n) l (by decide)
  rw [hl, hp] at good ⊢
  rw [w _ _ (by decide), w _ _ (by decide), w _ _ (by decide), LpModel.held_exact] at good
  refine ⟨of_decide_eq_true good, ?_⟩
  rw [low_word (p := arr + 8 * 14) ap (by decide) (by omega), low_word (p := arr + 8 * 14) al (by decide) (by omega), low_word (p :=
    arr + 8 * 14) al (by decide) (by omega),
    low_word (p := arr + 8 * 14) al (by decide) (by omega), hr, w _ _ (by decide), w _ _ (by decide), w _ _ (by decide)]
  rw [w _ _ (by decide)]
  rfl

/-- `s` with the words that `recordEnd` writes for a redemption of `shares` shares that leaves `owed` in quote unpaid. -/
def recordedAs (s : SvmState) (pool request owed shares : UInt64) : SvmState :=
  let b := ((s.writeU64 (pool + 88 + Pool.owedQuote) (s.readU64 (pool + 88 + Pool.owedQuote) + owed)).writeU64
    (pool + 88 + Pool.owedShares)
    (s.readU64 (pool + 88 + Pool.owedShares))).writeU64 (pool + 88 + Pool.pendingRedeemShares)
      (s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares)
  if owed = 0 then b else ((b.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) owed).writeU64 (request + 88 + Req.owedShares) 0

theorem record_ok {way pool request owed : UInt64} {u : Unit} {s t : SvmState} (h : recordEnd way owed 0 s = .ok u t) (hp :
    s.readU64 (way + Way.pool) = pool)
    (hr : s.readU64 (way + Way.request) = request) (ap : Account pool) (ar : Account request) (d : Aside pool request) (n :
      request ≠ pool)
    (kind : s.readU8 (request + 88 + Req.kind) ≠ 0) :
    (s.readU64 (pool + 88 + Pool.owedQuote)).toNat + owed.toNat < 2 ^ 64 ∧ s.readU64 (request + 88 + Req.amount) ≤ s.readU64
      (pool + 88 + Pool.pendingRedeemShares) ∧
      t = recordedAs s pool request owed (s.readU64 (request + 88 + Req.amount)) := by
  have w (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU64 (request + 88 + Req.amount) =
    y.readU64 (request + 88 + Req.amount) :=
    away_word ap ar d n l (by decide)
  have w8 (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU8 (request + 88 + Req.kind) =
    y.readU8 (request + 88 + Req.kind) :=
    away_byte ap ar d n l (by decide)
  steps [recordEnd, data_at] at h
  rw [hp, hr] at h
  steps [raise] at h
  obtain ⟨g1, -, h⟩ := h
  rw [LpModel.held_exact] at g1
  rw [w8 _ _ (by decide), w8 _ _ (by decide), w _ _ (by decide), w _ _ (by decide), ite_eq_right (by simpa using kind),
    other_word s ap (by decide) (by decide) (by decide)] at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨least, rfl⟩ := lower_ok l
  rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide)] at least h
  refine ⟨of_decide_eq_true g1, least, ?_⟩
  unfold recordedAs
  by_cases z : owed = 0
  · subst z
    simp only [ite_true]
    exact (pure_ok.mp h).2
  · rw [ite_eq_right z]
    rw [ite_eq_left (by simpa using z)] at h
    steps [pure_ok] at h
    exact h

section
variable {s : SvmState} {x o q v : UInt64} {b : UInt8}

theorem other_byte (a : Account x) (l : o.toNat ≤ 4096) (m : q.toNat ≤ 4096) (d : q.toNat < o.toNat ∨ o.toNat + 8 ≤ q.toNat) :
    (s.writeU64 (x + 88 + o) v).readU8 (x + 88 + q) = s.readU8 (x + 88 + q) := by
  have big := a.2
  have e1 := field_at a l; have e2 := field_at a m
  exact (wrote64 s (by omega)).mem _ (by omega)

theorem beside_byte (a : Account x) (l : o.toNat ≤ 4096) (m : q.toNat ≤ 4096) (d : q ≠ o) : (s.writeU8 (x + 88 + o) b).readU8
    (x + 88 + q) = s.readU8 (x + 88 + q) := by
  have e1 := field_at a l; have e2 := field_at a m
  have : q.toNat ≠ o.toNat := fun e => d (UInt64.toNat_inj.mp e)
  exact (wrote8 s).mem _ (by omega)
end

theorem aside_symm {x y : UInt64} (d : Aside x y) : Aside y x := by
  rcases d with e | e | e
  · exact .inl e.symm
  · exact .inr (.inr e)
  · exact .inr (.inl e)

/-- What the program has written before the first order, from `s` to `u`: `lock` shares go to the locked shares of the pool and,
    unless there are none, into the lot; `owed` stays unpaid; `shares` shares are no longer pending. -/
structure Noted (s u : SvmState) (pool lot request way owed lock shares : UInt64) : Prop where
  setting : settingOf u = settingOf s
  sp : u.stackSp = s.stackSp
  /-- Only data of the pool, of the request and, if shares are locked, of the lot are written, and then the word `Way.lot`. -/
  far : ∀ y : UInt64, (y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) → (y.toNat < request.toNat + 88 ∨
    request.toNat + 10328 ≤ y.toNat) →
    (lock ≠ 0 → y.toNat < lot.toNat + 88 ∨ lot.toNat + 10328 ≤ y.toNat) → (lock ≠ 0 → y.toNat < way.toNat + 32 ∨ way.toNat + 40 ≤
      y.toNat) → u.mem y = s.mem y
  last : u.readU64 (way + Way.lot) = if lock = 0 then lot else request
  locked : u.readU64 (pool + 88 + Pool.lockedShares) = s.readU64 (pool + 88 + Pool.lockedShares) + lock
  pending : u.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares
  owes : u.readU64 (pool + 88 + Pool.owedQuote) = s.readU64 (pool + 88 + Pool.owedQuote) + owed
  /-- The other words of the pool. -/
  words : ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) → (q.toNat + 8 ≤ 568 ∨ 584 ≤ q.toNat) →
    (q.toNat + 8 ≤ 584 ∨ 592 ≤ q.toNat ∨ q = Pool.owedShares) →
    u.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q)
  /-- Without a remainder the request is as it was, otherwise it is a receipt for `owed`. -/
  kept : owed = 0 → ∀ q : UInt64, q.toNat ≤ 4096 → u.readU8 (request + 88 + q) = s.readU8 (request + 88 + q)
  receipt : owed ≠ 0 → u.readU8 (request + 88 + Req.state) = 3 ∧ u.readU64 (request + 88 + Req.owedQuote) = owed ∧
    u.readU64 (request + 88 + Req.owedShares) = 0 ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → u.readU8 (request + 88 + q) = s.readU8
      (request + 88 + q)
  lot_ : lock ≠ 0 → u.readU64 (lot + 88 + Lot.epoch) = s.readU64 (pool + 88 + Pool.lockEpoch) ∧ u.readU64 (lot + 88 + Lot.start) =
    s.readU64 (pool + 88 + Pool.lockedShares) ∧
    u.readU64 (lot + 88 + Lot.lock) = lock ∧ ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat < 16 ∨ 24 ≤ q.toNat) →
      (q.toNat < 88 ∨ 104 ≤ q.toNat) → u.readU8 (lot + 88 + q) = s.readU8 (lot + 88 + q)

/-- The premises about the three records that the program writes. -/
structure Records (s : SvmState) (pool lot request way : UInt64) : Prop where
  accPool : Account pool
  accLot : Account lot
  accRequest : Account request
  low : way.toNat + 40 ≤ ACC_MEM_LO.toNat
  poolRequest : Aside pool request ∧ request ≠ pool
  poolLot : Aside lot pool ∧ lot ≠ pool
  requestLot : Aside request lot

/-- The lock leaves the request alone, and all words of the pool but the locked shares. -/
theorem locked_same {s : SvmState} {pool lot request way lock : UInt64} (ap : Account pool) (al : Account lot) (ar :
    Account request) (low : way.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (d1 : Aside pool request) (n1 : request ≠ pool) (d2 : Aside lot pool) (n2 : lot ≠ pool) (d3 : Aside lot request) (n3 :
      lock ≠ 0 → lot ≠ request) :
    Same request s (if lock = 0 then s else lockedAs s lot pool request way lock) ∧
      ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 504 ∨ 512 ≤ q.toNat) →
        (if lock = 0 then s else lockedAs s lot pool request way lock).readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have ew : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
  by_cases z : lock = 0
  · rw [ite_eq_left z]; exact ⟨Same.refl _ _, fun _ _ _ => rfl⟩
  rw [ite_eq_right z]
  unfold lockedAs
  refine ⟨fun y my => ?_, fun q l h => ?_⟩
  · have e1 := inside_far d1 n1 my; have e2 := inside_far d3 (Ne.symm (n3 z)) my
    have r1 := ar.1; have r2 := my.1
    rw [(wrote64 _ (by omega)).mem y (by omega), write_far _ ap (by decide) e1, write_far _ al (by decide) e2, write_far _ al (by
      decide) e2, write_far _ al (by decide) e2]
  · rw [high_word ap (by omega) l, other_word (o := Pool.lockedShares) _ ap (by decide) l h, away_word al ap d2 (Ne.symm n2) (by
      decide) l, away_word al ap d2 (Ne.symm n2) (by decide) l,
      away_word al ap d2 (Ne.symm n2) (by decide) l]

theorem noted_of {s : SvmState} {pool lot request way owed lock shares : UInt64} (c : Records s pool lot request way) (apart :
    lock ≠ 0 → lot ≠ request) (hl : s.readU64 (way + Way.lot) = lot) :
    Noted s (recordedAs (if lock =
      0 then s else lockedAs s lot pool request way lock) pool request owed shares) pool lot request way owed lock shares := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨ap, al, ar, low, ⟨d1, n1⟩, ⟨d2, n2⟩, d3⟩ := c
  have d1' : Aside request pool := aside_symm d1
  have d3' : Aside lot request := aside_symm d3
  have d2' : Aside pool lot := aside_symm d2
  have ew : (way + Way.lot).toNat = way.toNat + 32 := plus (n := 32) (by simp; omega)
  -- the lock
  obtain ⟨keepB, poolB⟩ := locked_same (s := s) (lock := lock) ap al ar low d1 n1 d2 n2 d3' apart
  generalize eb : (if lock = 0 then s else lockedAs s lot pool request way lock) = b at keepB poolB ⊢
  have hb : settingOf b = settingOf s ∧ b.stackSp = s.stackSp := by
    subst eb; split <;> exact ⟨rfl, rfl⟩
  have farB : ∀ y : UInt64, (y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) → (lock ≠ 0 → y.toNat < lot.toNat + 88 ∨
    lot.toNat + 10328 ≤ y.toNat) →
      (lock ≠ 0 → y.toNat < way.toNat + 32 ∨ way.toNat + 40 ≤ y.toNat) → b.mem y = s.mem y := by
    intro y h1 h2 h3
    subst eb
    by_cases z : lock = 0
    · rw [ite_eq_left z]
    rw [ite_eq_right z]
    unfold lockedAs
    rw [(wrote64 _ (by omega)).mem y (by have := h3 z; omega), write_far _ ap (by decide) h1, write_far _ al (by decide) (h2 z),
      write_far _ al (by decide) (h2 z), write_far _ al (by decide) (h2 z)]
  have lastB : b.readU64 (way + Way.lot) = if lock = 0 then lot else request := by
    subst eb
    by_cases z : lock = 0
    · rw [ite_eq_left z, ite_eq_left z, hl]
    · rw [ite_eq_right z, ite_eq_right z]; exact SvmState.readU64_writeU64_same ..
  have lockB : b.readU64 (pool + 88 + Pool.lockedShares) = s.readU64 (pool + 88 + Pool.lockedShares) + lock := by
    subst eb
    by_cases z : lock = 0
    · rw [ite_eq_left z, z, UInt64.add_zero]
    rw [ite_eq_right z]
    unfold lockedAs
    rw [high_word ap (by omega) (by decide), SvmState.readU64_writeU64_same]
  have reqB (q : UInt64) (l : q.toNat ≤ 4096) := LpCollected.byte_at keepB ar (o := q) l
  have lotB : lock ≠ 0 → b.readU64 (lot + 88 + Lot.epoch) = s.readU64 (pool + 88 + Pool.lockEpoch) ∧
    b.readU64 (lot + 88 + Lot.start) = s.readU64 (pool + 88 + Pool.lockedShares) ∧
      b.readU64 (lot + 88 + Lot.lock) = lock ∧ ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat < 16 ∨ 24 ≤ q.toNat) →
        (q.toNat < 88 ∨ 104 ≤ q.toNat) → b.readU8 (lot + 88 + q) = s.readU8 (lot + 88 + q) := by
    intro z
    subst eb
    rw [ite_eq_right z]
    unfold lockedAs
    have n16 : (Lot.epoch).toNat = 16 := rfl
    have n88 : (Lot.start).toNat = 88 := rfl
    have n96 : (Lot.lock).toNat = 96 := rfl
    refine ⟨?_, ?_, ?_, fun q l h1 h2 => ?_⟩
    · rw [high_word al (by omega) (by decide), away_word ap al d2' n2 (by decide) (by decide), other_word _ al (by decide) (by
        decide) (by decide), other_word _ al (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [high_word al (by omega) (by decide), away_word ap al d2' n2 (by decide) (by decide), other_word _ al (by decide) (by
        decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [high_word al (by omega) (by decide), away_word ap al d2' n2 (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [high_byte al (by omega) l, away_byte ap al d2' n2 (by decide) l, other_byte al (by decide) l (by omega), other_byte al (by
        decide) l (by omega), other_byte al (by decide) l (by omega)]
  clear eb hl
  -- the counters
  generalize ec : ((b.writeU64 (pool + 88 + Pool.owedQuote) (b.readU64 (pool + 88 + Pool.owedQuote) + owed)).writeU64
    (pool + 88 + Pool.owedShares)
    (b.readU64 (pool + 88 + Pool.owedShares))).writeU64 (pool + 88 + Pool.pendingRedeemShares)
      (b.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares) = c
  have n568 : (Pool.pendingRedeemShares).toNat = 568 := rfl
  have n576 : (Pool.owedQuote).toNat = 576 := rfl
  have n584 : (Pool.owedShares).toNat = 584 := rfl
  have farC (y : UInt64) (h : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) : c.mem y = b.mem y := by
    subst ec
    rw [write_far _ ap (by decide) h, write_far _ ap (by decide) h, write_far _ ap (by decide) h]
  have pendC : c.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares := by
    subst ec
    rw [SvmState.readU64_writeU64_same, poolB _ (by decide) (by decide)]
  have owesC : c.readU64 (pool + 88 + Pool.owedQuote) = s.readU64 (pool + 88 + Pool.owedQuote) + owed := by
    subst ec
    rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same, poolB _ (by decide) (by decide)]
  have wordC (q : UInt64) (l : q.toNat ≤ 4096) (h2 : q.toNat + 8 ≤ 568 ∨ 584 ≤ q.toNat) (h3 : q.toNat + 8 ≤ 584 ∨ 592 ≤ q.toNat ∨
    q = Pool.owedShares) :
      c.readU64 (pool + 88 + q) = b.readU64 (pool + 88 + q) := by
    subst ec
    rw [other_word _ ap (by decide) l (by omega)]
    by_cases e : q = Pool.owedShares
    · subst e; exact SvmState.readU64_writeU64_same ..
    · rw [other_word _ ap (by decide) l (by rcases h3 with h | h | h <;> first | exact absurd h e | omega), other_word _ ap (by
        decide) l (by omega)]
  have setC : settingOf c = settingOf b ∧ c.stackSp = b.stackSp := by subst ec; exact ⟨rfl, rfl⟩
  have lowC : c.readU64 (way + Way.lot) = b.readU64 (way + Way.lot) := read64_same (by omega) fun y _ _ =>
    farC y (.inl (by have := ap.1; omega))
  have reqC (q : UInt64) (l : q.toNat ≤ 4096) : c.readU8 (request + 88 + q) = b.readU8 (request + 88 + q) :=
    LpCollected.byte_at (s := b) (fun y h => farC y (inside_far d1 n1 h)) ar l
  have lotC : Same lot b c := fun y h => farC y (inside_far d2' n2 h)
  -- the receipt
  have eu : recordedAs b pool request owed shares = if owed = 0 then c else
    ((c.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64 (request + 88 + Req.owedQuote) owed).writeU64
      (request + 88 + Req.owedShares) 0 := by rw [← ec]; rfl
  rw [eu]
  clear ec eu
  generalize eu : (if owed = 0 then c else ((c.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) owed).writeU64
      (request + 88 + Req.owedShares) 0) = u
  have er := field_at ar (o := Req.state) (by decide)
  have n11 : (Req.state).toNat = 11 := rfl
  have n184 : (Req.owedQuote).toNat = 184 := rfl
  have n192 : (Req.owedShares).toNat = 192 := rfl
  have farU (y : UInt64) (h : y.toNat < request.toNat + 88 ∨ request.toNat + 10328 ≤ y.toNat) : u.mem y = c.mem y := by
    subst eu
    split
    · rfl
    · rw [write_far _ ar (by decide) h, write_far _ ar (by decide) h]
      exact (wrote8 c).mem y (by omega)
  have setU : settingOf u = settingOf c ∧ u.stackSp = c.stackSp := by subst eu; split <;> exact ⟨rfl, rfl⟩
  have poolU : Same pool c u := fun y h => farU y (inside_far d1' (Ne.symm n1) h)
  have wayU : u.readU64 (way + Way.lot) = c.readU64 (way + Way.lot) := read64_same (by omega) fun y _ _ =>
    farU y (.inl (by have := ar.1; omega))
  have wordU (q : UInt64) (l : q.toNat ≤ 4096) := poolU.word ap (o := q) l
  refine ⟨setU.1.trans (setC.1.trans hb.1), setU.2.trans (setC.2.trans hb.2), fun y h1 h2 h3 h4 => (farU y h2).trans
    ((farC y h1).trans (farB y h1 h3 h4)), ?_, ?_, ?_, ?_, ?_, fun z q l => ?_, fun z => ?_, fun z => ?_⟩
  · rw [wayU, lowC, lastB]
  · rw [wordU _ (by decide), wordC _ (by decide) (by decide) (by decide), lockB]
  · rw [wordU _ (by decide), pendC]
  · rw [wordU _ (by decide), owesC]
  · intro q l h1 h2 h3
    rw [wordU q l, wordC q l h2 h3, poolB q l h1]
  · rw [← eu, ite_eq_left z, reqC q l, reqB q l]
  · rw [← eu, ite_eq_right z]
    refine ⟨?_, ?_, SvmState.readU64_writeU64_same .., fun q l h1 h2 => ?_⟩
    · rw [other_byte ar (by decide) (by decide) (by decide), other_byte ar (by decide) (by decide) (by decide)]
      simp [SvmState.writeU8, SvmState.readU8]
    · rw [other_word _ ar (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [other_byte ar (by decide) l (by omega), other_byte ar (by decide) l (by omega), beside_byte ar (by decide) l h1, reqC q l,
        reqB q l]
  · have k : Same lot b u := lotC.trans fun y h => farU y (inside_far d3 (apart z) h)
    obtain ⟨h1, h2, h3, h4⟩ := lotB z
    exact ⟨(k.word al (by decide)).trans h1, (k.word al (by decide)).trans h2, (k.word al (by decide)).trans h3, fun q l a b =>
      (LpCollected.byte_at k al l).trans (h4 q l a b)⟩

/-! ### The closing -/

/-- The owner field, the current length and the 208 data bytes of the account at `request` are zero. Of its flags, original
    length, key and lamports nothing is said. -/
def ClosedRequest (t : SvmState) (request : UInt64) : Prop :=
  ∀ y : UInt64, request.toNat + 40 ≤ y.toNat ∧ y.toNat < request.toNat + 72 ∨ request.toNat + 80 ≤ y.toNat ∧
    y.toNat < request.toNat + 296 → t.mem y = 0

theorem back_ok {a dest : UInt64} {u : Unit} {s t : SvmState} (h : giveBack a dest s = .ok u t) (w1 : Account a) (w2 : Account dest)
    (d : Aside a dest) :
    (∀ y : UInt64, a.toNat + 40 ≤ y.toNat ∧ y.toNat < a.toNat + 72 ∨ a.toNat + 80 ≤ y.toNat ∧ y.toNat < a.toNat + 88 →
      t.mem y = 0) ∧
      ∀ y : UInt64, (y.toNat < a.toNat + 40 ∨ a.toNat + 88 ≤ y.toNat) → (y.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ y.toNat) →
        t.mem y = s.mem y := by
  have l1 := w1.2; have l2 := w2.2
  steps [giveBack, AccountView.lamports, AccountView.setLamports] at h
  obtain ⟨_, s4, c4, -, rfl⟩ := h
  have at' (o : UInt64) (l : o.toNat ≤ 512) : (a + o).toNat = a.toNat + o.toNat := plus (by omega)
  have o40 : (AccountView.ownerPtr a).toNat = a.toNat + 40 := at' 40 (by decide)
  have o80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := at' 80 (by decide)
  have o72 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := at' 72 (by decide)
  have e72 : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := plus (n := 72) (by simp; omega)
  have x5 := wrote64 s (p := a + ABI.accDataLenOffset) (v := 0) (by omega)
  obtain ⟨x6, z6⟩ := clear_ok c4 (by omega)
  have x7 := wrote64 s4 (p := a + ABI.accLamportsOffset) (v := 0) (by omega)
  have x8 := wrote64 (s4.writeU64 (a + ABI.accLamportsOffset) 0) (p := dest + ABI.accLamportsOffset)
    (v := s4.readU64 (dest + ABI.accLamportsOffset) + s4.readU64 (a + ABI.accLamportsOffset)) (by omega)
  refine ⟨fun y h => ?_, fun y h1 h2 => (x8.mem y (by omega)).trans <| (x7.mem y (by omega)).trans <| (x6.mem y (by omega)).trans
    (x5.mem y (by omega))⟩
  have far : y.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ y.toNat := by rcases d with rfl | d | d <;> omega
  refine (x8.mem y (by omega)).trans ((x7.mem y (by omega)).trans ?_)
  by_cases b6 : y.toNat < a.toNat + 72
  · exact z6 y (by omega) (by omega)
  · exact (x6.mem y (by omega)).trans (zero_bytes _ (by omega) (by omega))

/-- From `s` to `t` the bytes from `p` to `q` became zero, and no others changed. -/
def Cleared (p q : Nat) (s t : SvmState) : Prop := (∀ y : UInt64, p ≤ y.toNat → y.toNat < q → t.mem y = 0) ∧ ∀ y : UInt64,
    y.toNat < p ∨ q ≤ y.toNat → t.mem y = s.mem y

theorem Cleared.add {p q r : Nat} {s t u : SvmState} (a : Cleared p q s t) (b : Cleared q r t u) (h : p ≤ q) (h' : q ≤ r) :
    Cleared p r s u := by
  refine ⟨fun y h1 h2 => ?_, fun y o => (b.2 y (by omega)).trans (a.2 y (by omega))⟩
  by_cases c : y.toNat < q
  · exact (b.2 y (.inl c)).trans (a.1 y h1 c)
  · exact b.1 y (by omega) h2

theorem cleared_key {p : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : clearKey p s = .ok u t) (e : p.toNat = n) (w :
    p.toNat + 32 < 2 ^ 64) : Cleared n (n + 32) s t := by
  obtain ⟨x, z⟩ := clear_ok h w
  exact ⟨fun y h1 h2 => z y (by omega) (by omega), fun y o => x.mem y (by omega)⟩

theorem cleared_word {p : UInt64} {n : Nat} {s : SvmState} (e : p.toNat = n) (w : p.toNat + 8 < 2 ^ 64) : Cleared n (n + 8) s
    (s.writeU64 p 0) :=
  ⟨fun _ h1 h2 => zero_bytes _ (by omega) (by omega), fun y o => (wrote64 s (by omega)).mem y (by omega)⟩

/-- Closing a request empties it, and changes nothing else but the lamports of the two accounts. -/
theorem request_closed {a dest : UInt64} {u : Unit} {s t : SvmState} (h : closeRequest a dest s = .ok u t) (w1 : Account a) (w2 :
    Account dest)
    (d : Aside a dest) : ClosedRequest t a ∧
      ∀ y : UInt64, (y.toNat < a.toNat ∨ a.toNat + 296 ≤ y.toNat) → (y.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ y.toNat) →
        t.mem y = s.mem y := by
  have l1 := w1.2
  steps [closeRequest] at h
  obtain ⟨_, s1, c1, _, s2, c2, _, s3, c3, _, s4, c4, _, s5, c5, _, s6, c6, h⟩ := h
  have e (o : UInt64) (l : o.toNat ≤ 512) : (AccountView.dataPtr a + o).toNat = a.toNat + 88 + o.toNat := field_at w1 (by omega)
  have e0 : (AccountView.dataPtr a).toNat = a.toNat + 88 := plus (n := 88) (by simp; omega)
  have k1 := cleared_key c1 e0 (by omega)
  have k2 := cleared_key c2 (n := a.toNat + 88 + 32) (e 32 (by decide)) (by rw [e 32 (by decide)]; simp; omega)
  have k3 := cleared_key c3 (n := a.toNat + 88 + 64) (e 64 (by decide)) (by rw [e 64 (by decide)]; simp; omega)
  have k4 := cleared_key c4 (n := a.toNat + 88 + 96) (e 96 (by decide)) (by rw [e 96 (by decide)]; simp; omega)
  have k5 := cleared_key c5 (n := a.toNat + 88 + 128) (e 128 (by decide)) (by rw [e 128 (by decide)]; simp; omega)
  have k6 := cleared_key c6 (n := a.toNat + 88 + 160) (e 160 (by decide)) (by rw [e 160 (by decide)]; simp; omega)
  have k7 := cleared_word (s := s6) (n := a.toNat + 88 + 192) (e 192 (by decide)) (by rw [e 192 (by decide)]; simp; omega)
  have k8 := cleared_word (s := s6.writeU64 (AccountView.dataPtr a + 192) 0) (n := a.toNat + 88 + 200) (e 200 (by decide)) (by
    rw [e 200 (by decide)]; simp; omega)
  have k := ((((((k1.add k2 (by omega) (by omega)).add k3 (by omega) (by omega)).add k4 (by omega) (by omega)).add k5 (by omega) (by
    omega)).add k6 (by omega)
    (by omega)).add k7 (by omega) (by omega)).add k8 (by omega) (by omega)
  clear k1 k2 k3 k4 k5 k6 k7 k8 c1 c2 c3 c4 c5 c6 e
  obtain ⟨zero, rest⟩ := back_ok h w1 w2 d
  refine ⟨fun y h => ?_, fun y h1 h2 => (rest y (by omega) h2).trans (k.2 y (by omega))⟩
  by_cases b : y.toNat < a.toNat + 88
  · exact zero y (by omega)
  · exact (rest y (by omega) (by rcases d with rfl | d | d <;> omega)).trans (k.1 y (by omega) (by omega))

/-- What the end of an instruction has closed, from `x` to `t`: the account `last` if it is not the request, and the request if it
    was still pending. Everything else but the lamports of the owner is as it was. -/
structure Closing (x t : SvmState) (last request owner : UInt64) : Prop where
  lot : last ≠ request → Closed t last
  request_ : x.readU8 (request + 88 + Req.state) = 0 → ClosedRequest t request
  rest : ∀ y : UInt64, (last ≠ request → y.toNat < last.toNat ∨ last.toNat + 192 ≤ y.toNat) →
    (x.readU8 (request + 88 + Req.state) = 0 → y.toNat < request.toNat ∨ request.toNat + 296 ≤ y.toNat) →
      (y.toNat < owner.toNat + 72 ∨ owner.toNat + 80 ≤ y.toNat) → t.mem y = x.mem y

theorem ended_ok {way last request owner : UInt64} {u : Unit} {x t : SvmState} (h : closeEnded way x = .ok u t) (hr :
    x.readU64 (way + Way.request) = request)
    (ho : x.readU64 (way + Way.owner) = owner) (hl : x.readU64 (way + Way.lot) = last) (al : Account last) (ar : Account request)
      (ao : Account owner)
    (d1 : Aside last owner) (d2 : Aside request owner) (d3 : Aside last request) : Closing x t last request owner := by
  unfold closeEnded at h
  obtain ⟨_, x1, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  obtain ⟨_, x1, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  obtain ⟨_, x1, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  rw [hr, ho, hl] at h
  have after {z : SvmState} (h : (loadU8 (AccountView.dataPtr request) Req.state >>= fun b =>
    if b.toUInt64 == statePending then closeRequest request owner else pure ()) z = .ok u t) :
      (z.readU8 (request + 88 + Req.state) = 0 → ClosedRequest t request) ∧
        ∀ y : UInt64, (z.readU8 (request + 88 + Req.state) = 0 → y.toNat < request.toNat ∨ request.toNat + 296 ≤ y.toNat) →
          (y.toNat < owner.toNat + 72 ∨ owner.toNat + 80 ≤ y.toNat) → t.mem y = z.mem y := by
    obtain ⟨_, z1, l, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := load8_ok.mp l
    obtain rfl := e.symm
    rw [data_at] at h
    by_cases c : z.readU8 (request + 88 + Req.state) = 0
    · rw [c, ite_eq_left (by decide)] at h
      obtain ⟨k1, k2⟩ := request_closed h ar ao d2
      exact ⟨fun _ => k1, fun y h1 h2 => k2 y (h1 c) h2⟩
    · rw [ite_eq_right (fun e => c (UInt8.toNat_inj.mp (by
        simpa [statePending] using congrArg UInt64.toNat (eq_of_beq e) : (z.readU8 (request + 88 + Req.state)).toNat = (0 :
          UInt8).toNat)))] at h
      obtain ⟨-, rfl⟩ := pure_ok.mp h
      exact ⟨fun e => absurd e c, fun _ _ _ => rfl⟩
  by_cases n : last = request
  · rw [ite_eq_right (by simpa using n)] at h
    obtain ⟨k1, k2⟩ := after h
    exact ⟨fun e => absurd n e, k1, fun y _ h2 h3 => k2 y h2 h3⟩
  · rw [ite_eq_left (by simpa using n)] at h
    obtain ⟨_, z, c, h⟩ := bind_ok.mp h
    obtain ⟨k1, k2⟩ := after h
    obtain ⟨shut, rest⟩ := lot_closed c al ao d1
    have ey := field_at ar (o := Req.state) (by decide)
    have n11 : (Req.state).toNat = 11 := rfl
    have byte : z.readU8 (request + 88 + Req.state) = x.readU8 (request + 88 + Req.state) :=
      rest _ (by rcases d3 with e | e | e <;> first | exact absurd e n | omega) (by
        rcases d2 with e | e | e <;> first | omega | (subst e; omega))
    rw [byte] at k1 k2
    refine ⟨fun _ y hy => ?_, k1, fun y h1 h2 h3 => (k2 y h2 h3).trans (rest y (h1 n) h3)⟩
    refine (k2 y (fun _ => ?_) ?_).trans (shut y hy)
    · rcases d3 with e | e | e <;> first | exact absurd e n | omega
    · rcases d1 with e | e | e <;> first | omega | (subst e; omega)

/-- An account that is neither of the closed ones keeps the bytes `Inside` it. -/
theorem Closing.same {x t : SvmState} {last request owner y : UInt64} (h : Closing x t last request owner) (d1 : Aside last y) (d2 :
    Aside request y) (d3 : Aside owner y)
    (n1 : last ≠ request → y ≠ last) (n2 : x.readU8 (request + 88 + Req.state) = 0 → y ≠ request) : Same y x t := by
  intro b mb
  have m1 := mb.1; have m2 := mb.2.1; have m3 := mb.2.2
  refine h.rest b (fun n => ?_) (fun z => ?_) ?_
  · rcases d1 with e | e | e
    · exact absurd e.symm (n1 n)
    · omega
    · omega
  · rcases d2 with e | e | e
    · exact absurd e.symm (n2 z)
    · omega
    · omega
  · rcases d3 with e | e | e
    · subst e; omega
    · omega
    · omega

end PerpUpG0004.LpRedeemSteps
