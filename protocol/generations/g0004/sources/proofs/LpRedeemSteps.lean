/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The parts of `Wrapper.redeem`: the order that burns the shares, the words that the program itself writes before it, the
  transfer that gives shares back, and the closing of the request behind the last order. Nothing is assumed about what a
  called program writes.
-/
import PerpUpG0004.LpFigures
import PerpUpG0004.Wrapper.LpExecute

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRedeemSteps

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.LpSteps PerpUpG0004.LpFeeCalls
open PerpUpG0004.LpFeesSettled PerpUpG0004.LpCreated PerpUpG0004.LpPoolBlock PerpUpG0004.LpStages
open PerpUpG0004.LpAccounts (role)
open PerpUpG0004.CallFrame (Same Housed)
open PerpUpG0004.CallRules (address_same)

instance (w d m a : UInt64) : Silent (owedTo w d m a) := by silent [owedTo]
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

theorem burns_same {P Q : UInt64 → UInt64} (h : ∀ i : UInt64, i.toNat < 12 → P i = Q i) (tokens amount : UInt64) :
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
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 88 256 l) (i : UInt64) (k : i.toNat < 12) :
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
  LpAccounts.byte_at (s := s) (fun _ h => write_far s ax l (inside_far d n h)) ay m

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

/-- The four words at `way` name accounts of the instruction whose list is at `arr`: Token program 11, pool 1, owner 14 and
    request 14. They lie in the used stack below the list. -/
structure Party (s : SvmState) (arr way : UInt64) : Prop where
  low : s.stackSp.toNat ≤ way.toNat
  high : way.toNat + 32 ≤ arr.toNat
  token : s.readU64 way = role s arr 11
  pool : s.readU64 (way + Way.pool) = role s arr 1
  owner : s.readU64 (way + Way.owner) = role s arr 14
  request : s.readU64 (way + Way.request) = role s arr 13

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

theorem raise_ran {f a : UInt64} {u : Unit} {s t : SvmState} (h : raise f a s = .ok u t) (hi : ACC_MEM_LO.toNat ≤ f.toNat ∧
    f.toNat + 8 < 2 ^ 64) : Ran 0 s t := by
  steps [raise] at h
  obtain ⟨-, rfl⟩ := h
  exact ((Uses.refl s).ran).wrote (wrote64 s hi.2) hi.1

theorem lower_ran {f a : UInt64} {u : Unit} {s t : SvmState} (h : lower f a s = .ok u t) (hi : ACC_MEM_LO.toNat ≤ f.toNat ∧
    f.toNat + 8 < 2 ^ 64) : Ran 0 s t := by
  obtain ⟨-, rfl⟩ := lower_ok h
  exact ((Uses.refl s).ran).wrote (wrote64 s hi.2) hi.1

/-- `recordEnd` leaves the stack in use as it is. -/
theorem record_ran {way pool request q m : UInt64} {u : Unit} {s t : SvmState} (h : recordEnd way q m s = .ok u t) (hp :
    s.readU64 (way + Way.pool) = pool)
    (hr : s.readU64 (way + Way.request) = request) (ap : Account pool) (ar : Account request) : Ran 0 s t := by
  have hi {x o : UInt64} (a : Account x) (l : o.toNat ≤ 4096) : ACC_MEM_LO.toNat ≤ (x + 88 + o).toNat ∧
    (x + 88 + o).toNat + 8 < 2 ^ 64 := by
    have := a.1; have := a.2; have := field_at a l; omega
  unfold recordEnd at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  rw [hp, hr] at h
  simp only [data_at] at h
  obtain ⟨_, s1, r1, h⟩ := bind_ok.mp h
  obtain ⟨_, s2, r2, h⟩ := bind_ok.mp h
  have k2 := (raise_ran r1 (hi ap (by decide))).trans (raise_ran r2 (hi ap (by decide)))
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain rfl := (reads l).symm
  have last {z : SvmState} (k : Ran 0 s z) (h : (if (q != 0 || m != 0) = true then do
      storeU8 (request + 88) Req.state stateCollectible.toUInt8
      storeU64 (request + 88) Req.owedQuote q
      storeU64 (request + 88) Req.owedShares m
    else pure ()) z = .ok u t) : Ran 0 s t := by
    split at h
    · steps [store8_ok] at h
      subst h
      exact ((k.wrote (wrote8 _) (hi ar (by decide)).1).wrote (wrote64 _ (hi ar (by decide)).2) (hi ar (by decide)).1).wrote
        (wrote64 _ (hi ar (by decide)).2) (hi ar (by decide)).1
    · obtain ⟨-, rfl⟩ := pure_ok.mp h; exact k
  split at h
  · obtain ⟨_, s3, r3, h⟩ := bind_ok.mp h
    exact last (k2.trans (lower_ran r3 (hi ap (by decide)))) h
  · obtain ⟨_, s3, r3, h⟩ := bind_ok.mp h
    exact last (k2.trans (lower_ran r3 (hi ap (by decide)))) h

/-- `s` with the words that `recordEnd` writes for a request to redeem `shares` shares, when `quote` of a payment and `rest`
    shares stay owed. -/
def recordedAs (s : SvmState) (pool request quote rest shares : UInt64) : SvmState :=
  let b := ((s.writeU64 (pool + 88 + Pool.owedQuote) (s.readU64 (pool + 88 + Pool.owedQuote) + quote)).writeU64
    (pool + 88 + Pool.owedShares) (s.readU64 (pool + 88 + Pool.owedShares) + rest)).writeU64
      (pool + 88 + Pool.pendingRedeemShares) (s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares)
  if quote = 0 ∧ rest = 0 then b else ((b.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) quote).writeU64 (request + 88 + Req.owedShares) rest

theorem record_ok {way pool request quote rest : UInt64} {u : Unit} {s t : SvmState} (h : recordEnd way quote rest s = .ok u t)
    (hp : s.readU64 (way + Way.pool) = pool) (hr : s.readU64 (way + Way.request) = request) (ap : Account pool)
    (ar : Account request) (d : Aside pool request) (n : request ≠ pool) (kind : s.readU8 (request + 88 + Req.kind) ≠ 0) :
    (s.readU64 (pool + 88 + Pool.owedQuote)).toNat + quote.toNat < 2 ^ 64 ∧
      (s.readU64 (pool + 88 + Pool.owedShares)).toNat + rest.toNat < 2 ^ 64 ∧
      s.readU64 (request + 88 + Req.amount) ≤ s.readU64 (pool + 88 + Pool.pendingRedeemShares) ∧
      t = recordedAs s pool request quote rest (s.readU64 (request + 88 + Req.amount)) := by
  have w (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU64 (request + 88 + Req.amount) =
    y.readU64 (request + 88 + Req.amount) :=
    away_word ap ar d n l (by decide)
  have w8 (v m : UInt64) (l : m.toNat ≤ 4096) (y : SvmState) : (y.writeU64 (pool + 88 + m) v).readU8 (request + 88 + Req.kind) =
    y.readU8 (request + 88 + Req.kind) :=
    away_byte ap ar d n l (by decide)
  steps [recordEnd, data_at] at h
  rw [hp, hr] at h
  steps [raise] at h
  obtain ⟨g1, g2, h⟩ := h
  rw [LpModel.held_exact] at g1
  rw [LpModel.held_exact, other_word s ap (by decide) (by decide) (by decide)] at g2
  rw [w8 _ _ (by decide), w8 _ _ (by decide), w _ _ (by decide), w _ _ (by decide), ite_eq_right (by simpa using kind),
    other_word s ap (by decide) (by decide) (by decide)] at h
  obtain ⟨_, _, l, h⟩ := bind_ok.mp h
  obtain ⟨least, rfl⟩ := lower_ok l
  rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide)] at least h
  refine ⟨of_decide_eq_true g1, of_decide_eq_true g2, least, ?_⟩
  unfold recordedAs
  by_cases z : quote = 0 ∧ rest = 0
  · rw [ite_eq_left z]
    rw [ite_eq_right (by simp [z.1, z.2])] at h
    exact (pure_ok.mp h).2
  · rw [ite_eq_right z]
    rw [ite_eq_left (by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      by_cases q : quote = 0
      · exact .inr fun r => z ⟨q, r⟩
      · exact .inl q)] at h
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

/-- What the program has written before the first order, from `s` to `u`: `shares` shares are no longer pending, and `quote` of
    the payment and `rest` shares stay owed. -/
structure Noted (s u : SvmState) (pool request quote rest shares : UInt64) : Prop where
  setting : settingOf u = settingOf s
  sp : u.stackSp = s.stackSp
  /-- Only data of the pool and of the request are written. -/
  far : ∀ y : UInt64, (y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) → (y.toNat < request.toNat + 88 ∨
    request.toNat + 10328 ≤ y.toNat) → u.mem y = s.mem y
  pending : u.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares
  owesQuote : u.readU64 (pool + 88 + Pool.owedQuote) = s.readU64 (pool + 88 + Pool.owedQuote) + quote
  owesShares : u.readU64 (pool + 88 + Pool.owedShares) = s.readU64 (pool + 88 + Pool.owedShares) + rest
  /-- The other words of the pool. -/
  words : ∀ q : UInt64, q.toNat ≤ 4096 → (q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) →
    u.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q)
  /-- Without a remainder the request is as it was, otherwise it is a receipt for what is owed. -/
  kept : quote = 0 ∧ rest = 0 → ∀ q : UInt64, q.toNat ≤ 4096 → u.readU8 (request + 88 + q) = s.readU8 (request + 88 + q)
  receipt : ¬ (quote = 0 ∧ rest = 0) → u.readU8 (request + 88 + Req.state) = 3 ∧ u.readU64 (request + 88 + Req.owedQuote) = quote ∧
    u.readU64 (request + 88 + Req.owedShares) = rest ∧
    ∀ q : UInt64, q.toNat ≤ 4096 → q ≠ Req.state → (q.toNat < 184 ∨ 200 ≤ q.toNat) → u.readU8 (request + 88 + q) = s.readU8
      (request + 88 + q)

theorem noted_of (s : SvmState) {pool request quote rest shares : UInt64} (ap : Account pool) (ar : Account request)
    (d : Aside pool request) (n : request ≠ pool) :
    Noted s (recordedAs s pool request quote rest shares) pool request quote rest shares := by
  have n568 : (Pool.pendingRedeemShares).toNat = 568 := rfl
  have n576 : (Pool.owedQuote).toNat = 576 := rfl
  have n584 : (Pool.owedShares).toNat = 584 := rfl
  have n11 : (Req.state).toNat = 11 := rfl
  have n184 : (Req.owedQuote).toNat = 184 := rfl
  have n192 : (Req.owedShares).toNat = 192 := rfl
  have er := field_at ar (o := Req.state) (by decide)
  unfold recordedAs
  dsimp only
  generalize ec : ((s.writeU64 (pool + 88 + Pool.owedQuote) (s.readU64 (pool + 88 + Pool.owedQuote) + quote)).writeU64
    (pool + 88 + Pool.owedShares) (s.readU64 (pool + 88 + Pool.owedShares) + rest)).writeU64
      (pool + 88 + Pool.pendingRedeemShares) (s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares) = c
  have setC : settingOf c = settingOf s ∧ c.stackSp = s.stackSp := by subst ec; exact ⟨rfl, rfl⟩
  have farC (y : UInt64) (h : y.toNat < pool.toNat + 88 ∨ pool.toNat + 10328 ≤ y.toNat) : c.mem y = s.mem y := by
    subst ec
    rw [write_far _ ap (by decide) h, write_far _ ap (by decide) h, write_far _ ap (by decide) h]
  have pendC : c.readU64 (pool + 88 + Pool.pendingRedeemShares) = s.readU64 (pool + 88 + Pool.pendingRedeemShares) - shares := by
    subst ec; exact SvmState.readU64_writeU64_same ..
  have quoteC : c.readU64 (pool + 88 + Pool.owedQuote) = s.readU64 (pool + 88 + Pool.owedQuote) + quote := by
    subst ec
    rw [other_word _ ap (by decide) (by decide) (by decide), other_word _ ap (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  have sharesC : c.readU64 (pool + 88 + Pool.owedShares) = s.readU64 (pool + 88 + Pool.owedShares) + rest := by
    subst ec
    rw [other_word _ ap (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
  have wordC (q : UInt64) (l : q.toNat ≤ 4096) (h : q.toNat + 8 ≤ 568 ∨ 592 ≤ q.toNat) :
      c.readU64 (pool + 88 + q) = s.readU64 (pool + 88 + q) := by
    subst ec
    rw [other_word _ ap (by decide) l (by omega), other_word _ ap (by decide) l (by omega), other_word _ ap (by decide) l (by omega)]
  have reqC (q : UInt64) (l : q.toNat ≤ 4096) : c.readU8 (request + 88 + q) = s.readU8 (request + 88 + q) :=
    LpAccounts.byte_at (s := s) (fun y h => farC y (inside_far d n h)) ar l
  clear ec
  generalize eu : (if quote = 0 ∧ rest = 0 then c else ((c.writeU8 (request + 88 + Req.state) stateCollectible.toUInt8).writeU64
    (request + 88 + Req.owedQuote) quote).writeU64 (request + 88 + Req.owedShares) rest) = u
  have farU (y : UInt64) (h : y.toNat < request.toNat + 88 ∨ request.toNat + 10328 ≤ y.toNat) : u.mem y = c.mem y := by
    subst eu
    split
    · rfl
    · rw [write_far _ ar (by decide) h, write_far _ ar (by decide) h]
      exact (wrote8 c).mem y (by omega)
  have setU : settingOf u = settingOf c ∧ u.stackSp = c.stackSp := by subst eu; split <;> exact ⟨rfl, rfl⟩
  have poolU : Same pool c u := fun y h => farU y (inside_far (aside_symm d) (Ne.symm n) h)
  have wordU (q : UInt64) (l : q.toNat ≤ 4096) := poolU.word ap (o := q) l
  refine ⟨setU.1.trans setC.1, setU.2.trans setC.2, fun y h1 h2 => (farU y h2).trans (farC y h1), (wordU _ (by decide)).trans pendC,
    (wordU _ (by decide)).trans quoteC, (wordU _ (by decide)).trans sharesC, fun q l h => (wordU q l).trans (wordC q l h),
    fun z q l => ?_, fun z => ?_⟩
  · rw [← eu, ite_eq_left z, reqC q l]
  · rw [← eu, ite_eq_right z]
    refine ⟨?_, ?_, SvmState.readU64_writeU64_same .., fun q l h1 h2 => ?_⟩
    · rw [other_byte ar (by decide) (by decide) (by decide), other_byte ar (by decide) (by decide) (by decide)]
      simp [SvmState.writeU8, SvmState.readU8]
    · rw [other_word _ ar (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
    · rw [other_byte ar (by decide) l (by omega), other_byte ar (by decide) l (by omega), beside_byte ar (by decide) l h1, reqC q l]

/-! ### The transfer of shares or quote out of an escrow -/

/-- What `payAsset` leaves, from `b` to `y`: without an amount all accounts are as they were, otherwise a transfer went out that
    names `source` and `dest` as the accounts that it may write. -/
structure Handing (source mint dest pool amount : UInt64) (b y : SvmState) : Prop where
  ran : Ran 528 b y
  setting : settingOf y = settingOf b
  idle : amount = 0 → ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → y.mem a = b.mem a
  lets : ∀ (room : UInt64 → Nat) (K : UInt64 → Prop), Housed room K b → (∀ x ∈ [source, mint, dest, pool], K x) →
    Lets room K (fun x => amount ≠ 0 ∧ (x = source ∨ x = dest)) b y

/-- **A payment out of an escrow** is one order to the Token program, for exactly this amount, and none for zero. -/
theorem asset_runs {way token source mint dest pool amount : UInt64} {b : SvmState} (ht : b.readU64 way = token)
    (hp : b.readU64 (way + Way.pool) = pool) (stack : 528 ≤ b.stackSp.toNat) (low : b.stackSp.toNat ≤ way.toNat)
    (high : way.toNat + 32 ≤ ACC_MEM_LO.toNat) (a1 : Account source) (a2 : Account mint) (a3 : Account dest) (a4 : Account pool) :
    Runs (if amount = 0 then [] else [Asks ⟨token, source, mint, dest, pool, amount⟩]) (Handing source mint dest pool amount b)
      (payAsset way source dest mint amount) b := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold payAsset
  refine .next fun args c al => .next fun _ c1 w1 => .next fun _ c2 w2 => .next fun _ _ l1 => .next fun _ _ l2 => ?_
  obtain ⟨us, sp, ea, m1, m2⟩ := prepared (mint := mint) (amount := amount) al (by omega)
  have hc := setting_ok al
  obtain rfl := store64_ok.mp w1
  obtain rfl := store64_ok.mp w2
  have hd : settingOf ((c.writeU64 (args + 0) mint).writeU64 (args + 8) amount) = settingOf b := hc
  generalize (c.writeU64 (args + 0) mint).writeU64 (args + 8) amount = d at *
  obtain ⟨rfl, q⟩ := load64_ok.mp l1
  obtain rfl := q.symm
  obtain ⟨rfl, q⟩ := load64_ok.mp l2
  obtain rfl := q.symm
  have q1 := us.room; have q2 := us.low
  have spn := congrArg UInt64.toNat sp
  have e0 : way + Way.token = way := by unfold Way.token; exact UInt64.add_zero _
  have o8 : (way + Way.pool).toNat = way.toNat + 8 := plus (n := 8) (by simp; omega)
  rw [e0, (us.r64 (by omega) (by omega)).trans ht, (us.r64 (by omega) (by omega)).trans hp]
  have go := escrow_runs (token := token) (source := source) (dest := dest) (pool := pool) (args := args) (s := d)
    (c := Asks ⟨token, source, mint, dest, pool, amount⟩) (K := fun x => x ∈ [source, mint, dest, pool])
    (W := fun x => x = source ∨ x = dest) (by omega) (by omega) ⟨by omega, by omega⟩ a1 (by rw [m1]; exact a2) a3 a4
    (by rw [m1]; exact fun _ h => h) (.inl rfl) (.inr rfl) (by rintro _ (rfl | rfl) <;> assumption)
    (fun _ _ _ h => by rw [m1, m2] at h; exact h)
  rw [m2] at go
  refine ⟨go.1, fun _ y ey => ?_⟩
  obtain ⟨ran, frames, steady⟩ := go.2 _ _ ey
  have still (z : amount = 0) : y = d := by
    unfold payFromEscrow at ey
    obtain ⟨_, _, l, ey⟩ := bind_ok.mp ey
    obtain ⟨rfl, q⟩ := load64_ok.mp l
    obtain rfl := q.symm
    rw [m2, z, ite_eq_right (by decide)] at ey
    exact (pure_ok.mp ey).2
  have set : settingOf y = settingOf d := go.1.setting ey
  have high' (a : UInt64) (l : ACC_MEM_LO.toNat ≤ a.toNat) : d.mem a = b.mem a := us.mem a (by omega)
  refine ⟨Ran.wide (us.ran.trans ran) (by decide), set.trans hd, fun z a l => ?_, fun room K housed four => ?_⟩
  · rw [still z]; exact high' a l
  · have first : Lets room K (fun x => amount ≠ 0 ∧ (x = source ∨ x = dest)) b d := Lets.low housed hd high'
    by_cases z : amount = 0
    · rw [still z]; exact first
    obtain ⟨there, same, -⟩ := steady K four room first.housed
    refine first.trans ⟨set, fun y m => address_same (first.housed.accounts y m) (same y m (first.housed.accounts y m)),
      fun x ax bx keys => frames room x (fun y m => first.housed.sized y (four y m)) ax (fun y m => bx y (four y m)) fun m y w =>
        keys (four x m) y ⟨z, w⟩, there⟩ ?_
    rintro x ⟨-, rfl | rfl⟩ <;> exact four _ (by simp)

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

/-- What the end of an instruction has closed, from `x` to `t`: the request, if it was still pending. Everything else but the
    lamports of the owner is as it was. -/
structure Closing (x t : SvmState) (request owner : UInt64) : Prop where
  request_ : x.readU8 (request + 88 + Req.state) = 0 → ClosedRequest t request
  rest : ∀ y : UInt64, (x.readU8 (request + 88 + Req.state) = 0 → y.toNat < request.toNat ∨ request.toNat + 296 ≤ y.toNat) →
      (y.toNat < owner.toNat + 72 ∨ owner.toNat + 80 ≤ y.toNat) → t.mem y = x.mem y

theorem ended_ok {way request owner : UInt64} {u : Unit} {x t : SvmState} (h : closeEnded way x = .ok u t)
    (hr : x.readU64 (way + Way.request) = request) (ho : x.readU64 (way + Way.owner) = owner) (ar : Account request)
    (ao : Account owner) (d : Aside request owner) : Closing x t request owner := by
  unfold closeEnded at h
  obtain ⟨_, x1, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load64_ok.mp l
  obtain rfl := e.symm
  rw [hr] at h
  obtain ⟨_, z1, l, h⟩ := bind_ok.mp h
  obtain ⟨rfl, e⟩ := load8_ok.mp l
  obtain rfl := e.symm
  rw [data_at] at h
  by_cases c : x.readU8 (request + 88 + Req.state) = 0
  · rw [c, ite_eq_left (by decide)] at h
    obtain ⟨_, x1, l, h⟩ := bind_ok.mp h
    obtain ⟨rfl, e⟩ := load64_ok.mp l
    obtain rfl := e.symm
    rw [ho] at h
    obtain ⟨k1, k2⟩ := request_closed h ar ao d
    exact ⟨fun _ => k1, fun y h1 h2 => k2 y (h1 c) h2⟩
  · rw [ite_eq_right (fun e => c (UInt8.toNat_inj.mp (by
      simpa [statePending] using congrArg UInt64.toNat (eq_of_beq e) : (x.readU8 (request + 88 + Req.state)).toNat = (0 :
        UInt8).toNat)))] at h
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact ⟨fun e => absurd e c, fun _ _ _ => rfl⟩

/-- An account that is not the closed request keeps the bytes `Inside` it. -/
theorem Closing.same {x t : SvmState} {request owner y : UInt64} (h : Closing x t request owner) (d2 : Aside request y)
    (d3 : Aside owner y) (n2 : x.readU8 (request + 88 + Req.state) = 0 → y ≠ request) : Same y x t := by
  intro b mb
  have m1 := mb.1; have m2 := mb.2.1; have m3 := mb.2.2
  refine h.rest b (fun z => ?_) ?_
  · rcases d2 with e | e | e
    · exact absurd e.symm (n2 z)
    · omega
    · omega
  · rcases d3 with e | e | e
    · subst e; omega
    · omega
    · omega

end PerpUpG0004.LpRedeemSteps
