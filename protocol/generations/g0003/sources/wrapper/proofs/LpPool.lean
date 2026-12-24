/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The money of an open pool: every call by which it moves capital in Core, or shares. Every theorem is about the function
  that the program calls.
-/
import PerpUpG0003.Wrapper.LpSettle
import PerpUpG0003.Orders
import PerpUpG0003.LpReturn

namespace PerpUpG0003.LpPool

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.LpHandlers PerpUpG0003.LpReturn PerpUpG0003.Wrapper

instance (e i a : UInt64) (w g : UInt8) : Silent (entry e i a w g) := by silent [entry]
instance (b k t o a : UInt64) : Silent (collateralCall b k t o a) := by silent [collateralCall]
instance (a : UInt64) : Silent (capital a) := by silent [capital]
instance (a : UInt64) : Silent (supply a) := by silent [supply]
instance (s p : UInt64) : Silent (poolSigns s p) := by silent [poolSigns]

theorem signs_ok {s pool v : UInt64} {a t : SvmState} (h : poolSigns s pool a = .ok v t) (w : s.toNat + 144 < 2 ^ 64) : Wrote s.toNat 144 a t := by
  steps [poolSigns, signerFor] at h
  obtain ⟨_, _, h1, _, _, h2, _, _, h3, -, rfl⟩ := h
  exact ((start_wrote h1 (by decide) w).also ((part_in h2 (by decide) w).also (part_in h3 (by decide) w))).also ((in64 (by decide) w).also (in64 (by decide) w))

/-- The pool block: thirteen accounts, named by the words at `block`, which lie in the used stack. -/
structure Block (s : SvmState) (block : UInt64) : Prop where
  low : s.stackSp.toNat ≤ block.toNat
  high : block.toNat + 104 ≤ ACC_MEM_LO.toNat
  acc : ∀ i : UInt64, i.toNat < 13 → Account (s.readU64 (block + 8 * i))

theorem slot {block : UInt64} (h : block.toNat + 104 ≤ ACC_MEM_LO.toNat) {i : UInt64} (l : i.toNat < 13) : (block + 8 * i).toNat = block.toNat + 8 * i.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  rw [plus (by omega), e1]

theorem Block.same {k : Nat} {s t : SvmState} {block : UInt64} (b : Block s block) (r : Ran k s t) {i : UInt64} (l : i.toNat < 13) :
    t.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
  have h1 := b.low; have h2 := b.high; have e := slot b.high l
  exact r.r64 (by omega) (by omega)

theorem Block.keep {k : Nat} {s t : SvmState} {block : UInt64} (b : Block s block) (r : Ran k s t) : Block t block :=
  ⟨Nat.le_trans r.low b.low, b.high, fun i l => by rw [b.same r l]; exact b.acc i l⟩

theorem Block.clear_keep {k n : Nat} {s t : SvmState} {block x : UInt64} (b : Block s block) (r : Ran k s t) (h : Clear s block n x) (le : n ≤ 13) :
    Clear t block n x :=
  fun j l => by rw [b.same r (by omega)]; exact h j l

/-- Core's order to move `amount` between the pool's capital and the token account `tokens`: 6 pays in, 7 pays out. The
    pool signs. `P i` is the account at position `i` of the pool block. -/
def moves (P : UInt64 → UInt64) (tokens : UInt64) (op : UInt8) (amount : UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 1, 0), (P Blk.portfolio, 1, 0), (P Blk.pool, 0, 1), (tokens, 1, 0), (P Blk.quote, 0, 0), (P Blk.vault, 1, 0), (P Blk.token, 0, 0)]
  op := op
  amount := some amount

/-- The same with the market behind, which Core reads for a pool with a position. -/
def movesPositioned (P : UInt64 → UInt64) (tokens amount : UInt64) : Order :=
  { moves P tokens 7 amount with accounts := (moves P tokens 7 amount).accounts ++ [(P Blk.market, 0, 0)] }

theorem collateral_ok {buf block tokens op amount : UInt64} {u : Unit} {s t : SvmState} (h : collateralCall buf block tokens op amount s = .ok u t)
    (w : buf.toNat + 776 ≤ block.toNat) (top : block.toNat + 104 ≤ ACC_MEM_LO.toNat) :
    ∃ m, Filled s m buf 168 616 (moves (fun i => s.readU64 (block + 8 * i)) tokens 7 amount).accounts ∧ t = (m.writeU8 (buf + 616) op.toUInt8).writeU64 (buf + 617) amount := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  steps [collateralCall, entry, acc_ok] at h
  obtain ⟨_, _, ⟨_, _, m1, i1⟩, _, _, ⟨_, _, m2, i2⟩, _, _, ⟨_, _, m3, i3⟩, _, _, ⟨_, _, m4, i4⟩, _, _, ⟨_, _, m5, i5⟩, _, _, ⟨_, _, m6, i6⟩, _, _, ⟨_, _, m7, i7⟩, rfl⟩ := h
  have at' {l : List Seat} {v : SvmState} (f : Filled s v buf 168 616 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
    have e := slot top k
    exact f.word (by omega) (by omega)
  have z : buf.toNat + 616 < 2 ^ 64 := by omega
  have f1 := (Filled.start (b := buf) (i := 168) (n := 616) (s := s)).add (c := 0) m1 i1 rfl rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (at' f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (at' f2 _ (by decide)) rfl (by decide) z
  have f4 := f3.add (c := 3) m4 i4 rfl rfl (by decide) z
  have f5 := f4.add (c := 4) m5 i5 (at' f4 _ (by decide)) rfl (by decide) z
  have f6 := f5.add (c := 5) m6 i6 (at' f5 _ (by decide)) rfl (by decide) z
  exact ⟨_, f6.add (c := 6) m7 i7 (at' f6 _ (by decide)) rfl (by decide) z, rfl⟩

/-- **A move of the pool's capital** is one order to Core, for exactly this amount and this token account. -/
theorem move_core {block tokens op amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) m i → c m i) :
    Runs [c] (fun t => Ran 776 s t ∧ Spares (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) s t ∧
        Called (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) 776 s t) (moveCollateral block tokens op amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold moveCollateral
  refine .next fun buf s0 al => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (776 : UInt64).toNat = 776 := rfl
  have b0 : Block s0 block := b.keep us.ran
  obtain ⟨m, f, rfl⟩ := collateral_ok k1 (by omega) h2
  steps [keyAt, acc_ok] at k2
  obtain ⟨rfl, rfl⟩ := k2
  obtain ⟨-, rfl⟩ := acc_ok.mp k4
  have w1 := f.only
  have core : ((m.writeU8 (buf + 616) op.toUInt8).writeU64 (buf + 617) amount).readU64 (block + 8 * Blk.core) = s.readU64 (block + 8 * Blk.core) := by
    have e1 := slot h2 (i := Blk.core) (by decide)
    have e0 : (Blk.core).toNat = 11 := rfl
    have e2 : (buf + 617).toNat = buf.toNat + 617 := plus (by simp; omega)
    have e3 : (buf + 616).toNat = buf.toNat + 616 := plus (by simp; omega)
    rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), f.word (by omega) (by omega), us.ran.r64 (by omega) (by omega)]
  rw [core] at k3
  have e4 : (buf + 632).toNat = buf.toNat + 632 := plus (by simp; omega)
  have w := signs_ok k5 (by omega)
  rw [e4] at w
  have same : (moves (fun i => s0.readU64 (block + 8 * i)) tokens 7 amount).accounts = (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount).accounts := by
    have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
    simp only [moves]
    rw [at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide)]
  rw [same] at f
  have high : ∀ a ∈ (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount).accounts,
      ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62 := by
    intro a m
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b.acc _ (by decide)
    · exact b.acc _ (by decide)
    · exact b.acc _ (by decide)
    · exact g
    · exact b.acc _ (by decide)
    · exact b.acc _ (by decide)
    · exact b.acc _ (by decide)
  exact ⟨(ordered_as (d1 := 617) (k := 7) (c' := c) us e (by omega) f k3 w rfl (by decide) high seen).1,
    (ordered_called (d1 := 617) (k := 7) us e (by omega) f k3 w rfl (by decide) high).2⟩

theorem move_as {block tokens op amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) m i → c m i) :
    Runs [c] (fun t => Ran 776 s t ∧ Spares (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) s t) (moveCollateral block tokens op amount) s :=
  have z := move_core b g room seen
  ⟨z.1, fun a t r => ⟨(z.2 a t r).1, (z.2 a t r).2.1⟩⟩

/-- **A move of the pool's capital** is one order to Core, for exactly this amount and this token account. -/
theorem move_full {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat) :
    Runs [Placed (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount)] (fun t => Ran 776 s t ∧ Spares (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount) s t) (moveCollateral block tokens op amount) s :=
  move_as b g room fun _ _ _ p => p

theorem move_runs {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat) :
    Runs [Placed (moves (fun i => s.readU64 (block + 8 * i)) tokens op.toUInt8 amount)] (Ran 776 s) (moveCollateral block tokens op amount) s :=
  have z := move_full b g room
  ⟨z.1, fun a t r => (z.2 a t r).1⟩

/-- Core's order to pay the pool's accrued fee reward into the fee escrow (21); the reward recipient's address signs. -/
def rewards (P : UInt64 → UInt64) (amount : UInt64) : Order where
  program := P Blk.core
  accounts := [(P Blk.dex, 1, 0), (P Blk.market, 1, 0), (P Blk.reward, 0, 1), (P Blk.quote, 0, 0), (P Blk.vault, 1, 0), (P Blk.feeEscrow, 1, 0), (P Blk.token, 0, 0)]
  op := 21
  amount := some amount

/-- The Token program's order to mint shares into `tokens` (7), or to burn them out of it (8); the pool signs. -/
def shares (P : UInt64 → UInt64) (tokens op amount : UInt64) : Order where
  program := P Blk.token
  accounts := [(if op == 7 then P Blk.shareMint else tokens, 1, 0), (if op == 7 then tokens else P Blk.shareMint, 1, 0), (P Blk.pool, 0, 1)]
  op := op.toUInt8
  amount := some amount

/-- A word at `block`, behind the data written so far. -/
theorem beyond {s m : SvmState} {buf i d d1 p : UInt64} {n : Nat} {l : List Seat} {op : UInt8} {amount : UInt64} (f : Filled s m buf i n l)
    (c : d1.toNat = d.toNat + 1 ∧ buf.toNat + d.toNat + 9 ≤ p.toNat ∧ buf.toNat + n ≤ p.toNat ∧ p.toNat + 8 < 2 ^ 64) :
    ((m.writeU8 (buf + d) op).writeU64 (buf + d1) amount).readU64 p = s.readU64 p := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  have e2 : (buf + d1).toNat = buf.toNat + d1.toNat := plus (by omega)
  have e3 : (buf + d).toNat = buf.toNat + d.toNat := plus (by omega)
  rw [(wrote64 _ (by omega)).r64 (by omega) (by omega), (wrote8 _).r64 (by omega) (by omega), f.word (by omega) (by omega)]

theorem shares_as {block tokens op amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (g : Account tokens) (room : 416 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) m i → c m i) :
    Runs [c] (fun t => Ran 416 s t ∧ Spares (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) s t ∧
        Called (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) 416 s t) (changeShares block tokens op amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold changeShares
  refine .next fun buf s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (416 : UInt64).toNat = 416 := rfl
  have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
  refine next_acc <| next_acc ?_
  rw [at' _ (by decide), at' _ (by decide)]
  refine .next fun _ s1 k1 => .next fun _ s2 k2 => .next fun _ s3 k3 => .next fun _ _ d1 => .next fun _ _ d2 => .next fun _ _ k4 => .next fun _ s4 k5 => .next fun sg u k6 => ?_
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
  have f1 := (Filled.start (b := buf) (i := 88) (n := 256) (s := s0)).add (c := 0) m1 i1 rfl rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 rfl rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 rfl rfl (by decide) z
  have e1 := slot h2 (i := Blk.token) (by decide)
  have e0 : (Blk.token).toNat = 10 := rfl
  have n1 : (256 : UInt64).toNat = 256 := rfl
  rw [beyond f3 ⟨rfl, by omega, by omega, by omega⟩, at' _ (by decide)] at k5
  have e4 : (buf + 272).toNat = buf.toNat + 272 := plus (by simp; omega)
  have w := signs_ok k6 (by omega)
  rw [e4] at w
  have high : ∀ a ∈ (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount).accounts,
      ACC_MEM_LO.toNat ≤ a.1.toNat ∧ a.1.toNat < 2 ^ 62 := by
    intro a m
    simp only [shares, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · dsimp only; split
      · exact b.acc _ (by decide)
      · exact g
    · dsimp only; split
      · exact g
      · exact b.acc _ (by decide)
    · exact b.acc _ (by decide)
  exact ⟨(ordered_as (d1 := 257) (k := 3) (c' := c) us e (by omega) f3 k5 w rfl (by decide) high seen).1,
    (ordered_called (d1 := 257) (k := 3) us e (by omega) f3 k5 w rfl (by decide) high).2⟩

theorem shares_full {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount)] (fun t => Ran 416 s t ∧ Spares (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) s t ∧
        Called (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount) 416 s t) (changeShares block tokens op amount) s :=
  shares_as b g room fun _ _ _ p => p

theorem shares_runs {block tokens op amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 416 ≤ s.stackSp.toNat) :
    Runs [Placed (shares (fun i => s.readU64 (block + 8 * i)) tokens op amount)] (Ran 416 s) (changeShares block tokens op amount) s :=
  have h := shares_full (op := op) (amount := amount) b g room
  ⟨h.1, fun a t r => (h.2 a t r).1⟩

theorem reward_full {block amount : UInt64} {s : SvmState} (b : Block s block) (room : 704 ≤ s.stackSp.toNat) :
    Runs [Placed (rewards (fun i => s.readU64 (block + 8 * i)) amount)] (fun t => Ran 704 s t ∧ Spares (rewards (fun i => s.readU64 (block + 8 * i)) amount) s t) (claimReward block amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold claimReward
  refine .next fun buf s0 al => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (704 : UInt64).toNat = 704 := rfl
  have n1 : (544 : UInt64).toNat = 544 := rfl
  have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
  have z : buf.toNat + 544 < 2 ^ 64 := by omega
  have word {l : List Seat} {v : SvmState} (f : Filled s0 v buf 152 544 l) (i : UInt64) (k : i.toNat < 13) : v.readU64 (block + 8 * i) = s.readU64 (block + 8 * i) := by
    have e := slot h2 k
    exact (f.word (by omega) (by omega)).trans (at' i k)
  refine next_acc <| next_acc <| .next fun _ s1 k1 => next_acc <| .next fun _ s2 k2 => next_acc <| .next fun _ s3 k3 => next_acc <| .next fun _ s4 k4 => next_acc <|
    .next fun _ s5 k5 => next_acc <| .next fun _ s6 k6 => next_acc <| .next fun _ s7 k7 => .next fun _ _ d1 => .next fun _ _ d2 => .next fun _ _ k8 => .next fun _ s8 k9 => ?_
  steps [entry] at k1
  steps [entry] at k2
  steps [entry] at k3
  steps [entry] at k4
  steps [entry] at k5
  steps [entry] at k6
  steps [entry] at k7
  obtain ⟨_, _, m1, i1⟩ := k1
  obtain ⟨_, _, m2, i2⟩ := k2
  obtain ⟨_, _, m3, i3⟩ := k3
  obtain ⟨_, _, m4, i4⟩ := k4
  obtain ⟨_, _, m5, i5⟩ := k5
  obtain ⟨_, _, m6, i6⟩ := k6
  obtain ⟨_, _, m7, i7⟩ := k7
  obtain rfl := store8_ok.mp d1
  obtain rfl := store64_ok.mp d2
  steps [keyAt, acc_ok] at k8
  obtain ⟨rfl, rfl⟩ := k8
  have f1 := (Filled.start (b := buf) (i := 152) (n := 544) (s := s0)).add (c := 0) m1 i1 (at' _ (by decide)) rfl (by decide) z
  have f2 := f1.add (c := 1) m2 i2 (word f1 _ (by decide)) rfl (by decide) z
  have f3 := f2.add (c := 2) m3 i3 (word f2 _ (by decide)) rfl (by decide) z
  have f4 := f3.add (c := 3) m4 i4 (word f3 _ (by decide)) rfl (by decide) z
  have f5 := f4.add (c := 4) m5 i5 (word f4 _ (by decide)) rfl (by decide) z
  have f6 := f5.add (c := 5) m6 i6 (word f5 _ (by decide)) rfl (by decide) z
  have f7 := f6.add (c := 6) m7 i7 (word f6 _ (by decide)) rfl (by decide) z
  have e1 := slot h2 (i := Blk.core) (by decide)
  have e0 : (Blk.core).toNat = 11 := rfl
  rw [beyond f7 ⟨rfl, by omega, by omega, by omega⟩, at' _ (by decide)] at k9
  refine .next fun _ _ l1 => .next fun _ s9 p1 => .next fun sg u p2 => ?_
  obtain ⟨-, rfl⟩ := load8_ok.mp l1
  have e4 : (buf + 560).toNat = buf.toNat + 560 := plus (by simp; omega)
  have t : (buf + 560).toNat + 144 < 2 ^ 64 := by omega
  steps [signerFor] at p2
  obtain ⟨_, _, h3, -, rfl⟩ := p2
  have w := ((start_wrote p1 (by decide) t).also (part_in h3 (by decide) t)).also ((in64 (o := 128) (v := buf + 560 + 32) (by decide) t).also (in64 (o := 136) (v := 2 + 1) (by decide) t))
  rw [e4] at w
  exact ordered_full (d1 := 545) (k := 7) us e (by omega) f7 k9 w rfl (by decide) (by
    intro a m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact b.acc _ (by decide))

theorem reward_runs {block amount : UInt64} {s : SvmState} (b : Block s block) (room : 704 ≤ s.stackSp.toNat) :
    Runs [Placed (rewards (fun i => s.readU64 (block + 8 * i)) amount)] (Ran 704 s) (claimReward block amount) s :=
  have z := reward_full b room
  ⟨z.1, fun a t r => (z.2 a t r).1⟩

/-- An eighth account behind the data of an order with seven, then the head and the seeds. -/
theorem eighth {buf x amount program : UInt64} {op : UInt8} {l : List Seat} {o1 o2 o3 : Unit} {s m m1 m2 m3 u : SvmState} (f : Filled s m buf 168 616 l) (len : l.length = 7)
    (m8 : writeMeta (buf + 152) x 0 0 ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount) = .ok o1 m1) (i8 : writeAccountInfo (buf + 560) x m1 = .ok o2 m2)
    (k : writeInstruction buf (program + 8) (buf + 40) 8 (buf + 616) 9 m2 = .ok o3 m3) (w : Wrote (buf.toNat + 632) 144 m3 u) (z : buf.toNat + 776 < 2 ^ 64) :
    Rows u (buf + 40) (buf + 168) (l ++ [(x, 0, 0)]) ∧ Head u buf (program + 8) (buf + 40) 8 (buf + 616) 9 ∧ u.mem (buf + 616) = op ∧ u.readU64 (buf + 616 + 1) = amount ∧
      Touched (fun x => buf.toNat ≤ x ∧ x < buf.toNat + 776) s u := by
  have ad (o : UInt64) (h : o.toNat ≤ 776) : (buf + o).toNat = buf.toNat + o.toNat := plus (by omega)
  have e0 : (buf + 616).toNat = buf.toNat + 616 := ad 616 (by decide)
  have e1 : (buf + 617).toNat = buf.toNat + 617 := ad 617 (by decide)
  have e3 : (buf + 40).toNat = buf.toNat + 40 := ad 40 (by decide)
  have e4 : (buf + 168).toNat = buf.toNat + 168 := ad 168 (by decide)
  have e5 : (buf + 152).toNat = buf.toNat + 152 := ad 152 (by decide)
  have e6 : (buf + 560).toNat = buf.toNat + 560 := ad 560 (by decide)
  have q7 : buf + 616 + 1 = buf + 617 := by rw [UInt64.add_assoc]; rfl
  have n1 : (152 : UInt64).toNat = 152 := rfl
  have n2 : (560 : UInt64).toNat = 560 := rfl
  have w8 := wrote8 m (p := buf + 616) (v := op)
  have w64 := wrote64 (m.writeU8 (buf + 616) op) (p := buf + 617) (v := amount) (by omega)
  have a0 : ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount).readU64 (buf + 617) = amount := SvmState.readU64_writeU64_same ..
  have b0 : ((m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount).mem (buf + 616) = op := (w64.mem _ (by omega)).trans (by simp [SvmState.writeU8])
  have t0 := w8.touched.trans w64.touched
  generalize (m.writeU8 (buf + 616) op).writeU64 (buf + 617) amount = d at *
  obtain ⟨g1, g2, t1⟩ := seat_ok (n := 616) m8 i8 (by decide) (by omega)
  obtain ⟨hd, wh⟩ := head_ok k (by omega)
  have t2 := wh.touched
  have t3 := w.touched
  have t23 := t2.trans t3
  have r2 := rows_keep t1 l (rows_keep t0 l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)) (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  have r3 := rows_add (a := (x, 0, 0)) l r2 (by omega) (by omega) (by omega) (by omega) g1 g2
  have len' : (l ++ [((x, 0, 0) : Seat)]).length = 8 := by rw [List.length_append, len]; rfl
  have a1 := t1.word a0 (by omega) (fun x h => by omega)
  have all := ((f.only.trans t0).trans t1).trans t23
  refine ⟨rows_keep t23 _ r3 (by omega) (by omega) (fun x h => by omega) (fun x h => by omega), hd.keep t3 (by omega) (fun x h => by omega),
    (t23.mem _ (by omega)).trans ((t1.mem _ (by omega)).trans b0), ?_, fun x h => all.mem x (by omega), all.sp, all.calls⟩
  rw [q7]
  exact t23.word a1 (by omega) (fun x h => by omega)

theorem positioned_as {block tokens amount : UInt64} {s : SvmState} {c : Calls} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat)
    (seen : ∀ m i, Unwritten s m → Placed (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount) m i → c m i) :
    Runs [c]
      (fun t => Ran 776 s t ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount) s t) (withdrawPositioned block tokens amount) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := b.low; have h2 := b.high
  unfold withdrawPositioned
  refine .next fun buf s0 al => .next fun _ s1 k1 => .next fun _ _ k2 => .next fun _ s1' k0 => .next fun _ _ k2' => .next fun _ s2 k3 => .next fun _ _ k4 => .next fun sg u k5 => ?_
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) room
  have n : (776 : UInt64).toNat = 776 := rfl
  have n3 : (616 : UInt64).toNat = 616 := rfl
  have n1 : (152 : UInt64).toNat = 152 := rfl
  have n2 : (560 : UInt64).toNat = 560 := rfl
  have at' (i : UInt64) (l : i.toNat < 13) := b.same us.ran l
  obtain ⟨m, f, rfl⟩ := collateral_ok k1 (by omega) h2
  steps [entry] at k0
  obtain ⟨_, _, m8, i8⟩ := k0
  obtain ⟨rfl, rfl⟩ := acc_ok.mp k2
  steps [keyAt, acc_ok] at k2'
  obtain ⟨rfl, rfl⟩ := k2'
  obtain ⟨-, rfl⟩ := acc_ok.mp k4
  have i0 : (Blk.core).toNat = 11 := rfl
  have i2 : (Blk.market).toNat = 2 := rfl
  have c1 := slot h2 (i := Blk.core) (by decide)
  have c2 := slot h2 (i := Blk.market) (by decide)
  have e2 : (buf + 632).toNat = buf.toNat + 632 := plus (by simp; omega)
  have mk := (beyond (op := (7 : UInt64).toUInt8) (amount := amount) f (d := 616) (d1 := 617) (p := block + 8 * Blk.market) ⟨rfl, by omega, by omega, by omega⟩).trans (at' _ (by decide))
  have t1 := (seat_ok (n := 616) m8 i8 (by decide) (by omega)).2.2
  have ck := (t1.word (beyond (op := (7 : UInt64).toUInt8) (amount := amount) f (d := 616) (d1 := 617) (p := block + 8 * Blk.core) ⟨rfl, by omega, by omega, by omega⟩)
    (by omega) (fun x h => by omega)).trans (at' _ (by decide))
  rw [mk] at m8 i8
  rw [ck] at k3
  have w := signs_ok k5 (by omega)
  rw [e2] at w
  obtain ⟨rows, hd, op, am, all⟩ := eighth f rfl m8 i8 k3 w (by omega)
  have use : Uses 776 s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low, by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have same : (moves (fun i => s0.readU64 (block + 8 * i)) tokens 7 amount).accounts = (moves (fun i => s.readU64 (block + 8 * i)) tokens 7 amount).accounts := by
    simp only [moves]
    rw [at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide), at' _ (by decide)]
  rw [same] at rows
  refine sent_as (o := movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount) (d := 616) (len := 9) use e (by omega) rows hd rfl op ⟨rfl, am⟩
    (show (168 : UInt64).toNat + 56 * 8 ≤ 776 by decide) ?_ seen
  intro a m
  simp only [movesPositioned, moves, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b.acc _ (by decide)
  · exact b.acc _ (by decide)
  · exact b.acc _ (by decide)
  · exact g
  · exact b.acc _ (by decide)
  · exact b.acc _ (by decide)
  · exact b.acc _ (by decide)
  · exact b.acc _ (by decide)

theorem positioned_full {block tokens amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat) :
    Runs [Placed (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount)]
      (fun t => Ran 776 s t ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount) s t) (withdrawPositioned block tokens amount) s :=
  positioned_as b g room fun _ _ _ p => p

theorem Ran.more {j k : Nat} {s t : SvmState} (r : Ran j s t) (h : j ≤ k) : Ran k s t := ⟨r.mem, r.low, Nat.le_trans r.room (by omega)⟩

theorem positioned_runs {block tokens amount : UInt64} {s : SvmState} (b : Block s block) (g : Account tokens) (room : 776 ≤ s.stackSp.toNat) :
    Runs [Placed (movesPositioned (fun i => s.readU64 (block + 8 * i)) tokens amount)] (Ran 776 s) (withdrawPositioned block tokens amount) s :=
  have z := positioned_full b g room
  ⟨z.1, fun a t r => (z.2 a t r).1⟩

theorem spares_refl (o : Order) (s : SvmState) : Spares o s s :=
  ⟨fun _ x _ _ _ _ _ _ _ => Kept.refl x _, fun _ _ _ _ _ _ _ => rfl⟩

/-- What leaves the pool's capital: nothing for an amount of zero, one order to Core otherwise. -/
def withdrawal (P : UInt64 → UInt64) (tokens amount positioned : UInt64) : List Calls :=
  if amount = 0 then [] else [Placed (if positioned = 0 then moves P tokens 7 amount else movesPositioned P tokens amount)]

/-- **Capital leaves the pool** by at most one order, into the token account given, and never more than the capital that was
    read before. The order leaves the accounts of this program and the keys alone. -/
theorem withdraw_as {block v dest amount : UInt64} {s : SvmState} {c' : Calls} (b : Block s block) (g : Account dest) (room : 776 ≤ s.stackSp.toNat)
    (seen : amount ≠ 0 → ∀ m i, Unwritten s m → Placed (if s.readU64 (v + Val.positioned) = 0 then moves (fun i => s.readU64 (block + 8 * i)) dest 7 amount
      else movesPositioned (fun i => s.readU64 (block + 8 * i)) dest amount) m i → c' m i) :
    Runs (if amount = 0 then [] else [c'])
      (fun t => Ran 776 s t ∧ amount ≤ s.readU64 (v + Val.capital) ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) dest amount) s t)
      (withdraw block v dest amount) s := by
  unfold withdraw
  by_cases z : amount = 0
  · subst z
    rw [ite_eq_left (rfl : (0 : UInt64) = 0), ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)]
    exact .done fun _ _ h => by obtain ⟨-, rfl⟩ := pure_ok.mp h; exact ⟨Ran.more (ran_refl _) (by decide), UInt64.zero_le, spares_refl _ _⟩
  · rw [ite_eq_right z, ite_eq_right (show ¬ (amount == 0) = true from fun h => z (eq_of_beq h))]
    refine next_balance <| next_load64 <| next_load64 ?_
    have tail {m : SolanaM Unit} {c : Calls}
        (h : Runs [c] (fun t => Ran 776 s t ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) dest amount) s t) m s) :
        Runs [c] (fun t => Ran 776 s t ∧ amount ≤ s.readU64 (v + Val.capital) ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) dest amount) s t) (do
        m
        SolanaM.require (amount <= s.readU64 (v + Val.capital) && (← capital (← acc block Blk.portfolio)) == s.readU64 (v + Val.capital) - amount) errAccounting
        SolanaM.require ((← balance dest) - s.readU64 (dest + 88 + tokenAmount) == amount) errAccounting) s := by
      rw [← List.append_nil [c]]
      refine .part h.1 fun x t e => .done fun _ u k => ?_
      steps [acc_ok] at k
      obtain ⟨_, _, c1, y, _, _, c2, -, rfl⟩ := k
      obtain ⟨-, rfl⟩ := load64_ok.mp c1
      obtain ⟨-, rfl⟩ := load64_ok.mp c2
      rw [Bool.and_eq_true] at y
      have z := h.2 x _ e
      exact ⟨z.1, of_decide_eq_true y.1, z.2⟩
    by_cases y : s.readU64 (v + Val.positioned) = 0
    · rw [ite_eq_right (show ¬ (s.readU64 (v + Val.positioned) != 0) = true by simp [y])]
      have order := move_as (op := 7) (amount := amount) (c := c') b g room fun m i k p => seen z m i k (by rw [ite_eq_left y]; exact p)
      exact tail ⟨order.1, fun a t e => ⟨(order.2 a t e).1, (order.2 a t e).2.mono rfl fun _ m => List.mem_append_left _ m⟩⟩
    · rw [ite_eq_left (show (s.readU64 (v + Val.positioned) != 0) = true by simpa using y)]
      exact tail (positioned_as b g room fun m i k p => seen z m i k (by rw [ite_eq_right y]; exact p))

/-- **Capital leaves the pool** by at most one order, into the token account given, and never more than the capital that was
    read before. The order leaves the accounts of this program and the keys alone. -/
theorem withdraw_runs {block v dest amount : UInt64} {s : SvmState} (b : Block s block) (g : Account dest) (room : 776 ≤ s.stackSp.toNat) :
    Runs (withdrawal (fun i => s.readU64 (block + 8 * i)) dest amount (s.readU64 (v + Val.positioned)))
      (fun t => Ran 776 s t ∧ amount ≤ s.readU64 (v + Val.capital) ∧ Spares (movesPositioned (fun i => s.readU64 (block + 8 * i)) dest amount) s t)
      (withdraw block v dest amount) s :=
  withdraw_as b g room fun _ _ _ _ p => p

end PerpUpG0003.LpPool
