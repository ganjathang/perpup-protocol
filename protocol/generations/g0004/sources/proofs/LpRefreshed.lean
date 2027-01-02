/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  `RefreshIfStale`: an accepted one has found a market of Core at its account 0 and the price adapter at its account 3. It makes at
  most one call, to the adapter, which may write the market and nothing else. So every account whose key is another than that of
  the market keeps its owner, its length and its data.
-/
import PerpUpG0004.LpFounded
import PerpUpG0004.CallSends

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.LpRefreshed

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.CallFrame hiding Fits
open PerpUpG0004.CallSends
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpPoolBlock (coreProgram)
open PerpUpG0004.EntryProofs PerpUpG0004.GraduationMoney

/-- The price adapter, a constant of the program. -/
def adapterProgram : Pubkey := ⟨ADAPTER_PROGRAM_0, ADAPTER_PROGRAM_1, ADAPTER_PROGRAM_2, ADAPTER_PROGRAM_3⟩

/-! ### The two parts -/

/-- `refreshIfStale` up to its decision: the market, and whether its mark is of the clock's slot. -/
def looked (arr : UInt64) : SolanaM (UInt64 × Bool) := do
  let market ← Wrapper.acc arr 0
  SolanaM.require (← keyIs (AccountView.ownerPtr market) CORE_PROGRAM_0 CORE_PROGRAM_1 CORE_PROGRAM_2 CORE_PROGRAM_3) errPosition
  SolanaM.require ((← AccountView.dataLen market) == marketSize) errPosition
  SolanaM.require (← keyIs (← keyAt arr 3) ADAPTER_PROGRAM_0 ADAPTER_PROGRAM_1 ADAPTER_PROGRAM_2 ADAPTER_PROGRAM_3) errPosition
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) rc
  let last ← loadU64 (AccountView.dataPtr market) Mkt.lastOracleSlot
  let now ← loadU64 clock 0
  pure (market, last == now)

theorem refresh_split (arr : UInt64) :
    refreshIfStale arr = looked arr >>= fun x => if x.2 then pure () else newRound arr x.1 := by
  unfold refreshIfStale looked newRound
  simp only [bind_assoc, pure_bind]

instance (arr : UInt64) : Silent (looked arr) := by silent [looked]

section
variable {room : UInt64 → Nat} {s t : SvmState} {arr : UInt64}

/-- What the first part has found. -/
structure Found (s : SvmState) (arr : UInt64) : Prop where
  owner : readPubkey s (role s arr 0 + 40) = coreProgram
  size : s.readU64 (role s arr 0 + 80) = marketSize
  adapter : nameOf s arr 3 = adapterProgram

theorem looked_ok {m : UInt64} {b : Bool} (h : looked arr s = .ok (m, b) t) (stack : 40 ≤ s.stackSp.toNat) :
    m = role s arr 0 ∧ Found s arr ∧ Uses 40 s t := by
  steps [looked, LpSteps.acc_ok, keyAt, LpSteps.is_ok, AccountView.dataLen, AccountView.ownerPtr, AccountView.keyPtr] at h
  obtain ⟨owner, size, adapter, clock, u, al, rc, u1, ck, -, e, rfl⟩ := h
  obtain ⟨e1, -, us⟩ := alloc_ok al (by decide) stack
  have n40 : (40 : UInt64).toNat = 40 := rfl
  rw [n40] at e1 us
  exact ⟨congrArg Prod.fst e, ⟨of_decide_eq_true owner, eq_of_beq size, of_decide_eq_true adapter⟩,
    us.wrote (clock_wrote ck (by have := s.stackSp.toNat_lt; omega)) (by omega)⟩

theorem slot_of {n : Nat} {i : UInt64} (h : Input s arr n) (small : n ≤ 64) (l : i.toNat < n) :
    s.stackSp.toNat ≤ (arr + 8 * i).toNat ∧ (arr + 8 * i).toNat + 8 ≤ ACC_MEM_LO.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have a := h.low; have b := h.high
  have e1 : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have e2 : (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by rw [plus (by omega), e1]
  omega

theorem new_round_guard {u : Unit} (inp : Input s arr 5) (room : 512 ≤ s.stackSp.toNat)
    (h : newRound arr (role s arr 0) s = .ok u t) :
    Guard (GraduationMoney.At s arr [2, 0, 4, 1]) (GraduationMoney.At s arr [0]) 512 s t := by
  have listed {s0 u : SvmState} {b i j : UInt64} {n size : Nat} {l : List Seat} (us : Uses size s s0) (f : Filled s0 u b i n l)
      (e : b.toNat + size = s.stackSp.toNat) (le : n ≤ size) (lj : j.toNat < 5) :
      u.readU64 (arr + 8 * j) = s.readU64 (arr + 8 * j) := by
    have q := slot_of inp (by decide) lj
    have : ACC_MEM_LO.toNat = 0x400000000 := rfl
    exact old_word us f e le q.1 (by omega)
  unfold newRound at h
  simp only [entry, keyAt, Wrapper.acc, bind_assoc, pure_bind] at h
  take_step buf s0 al at h
  have hh := setting_ok al
  obtain ⟨e, -, us⟩ := alloc_ok al (by decide) (show (512 : UInt64).toNat ≤ s.stackSp.toNat from room)
  have n : (512 : UInt64).toNat = 512 := rfl
  rw [n] at e us
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := inp.low; have := inp.high; omega
  have w : buf.toNat + 512 < 2 ^ 64 := by omega
  have f0 : Filled s0 s0 buf 104 328 [] := .start
  nx a1 u1 g1 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g1
  nx _x t1 m1 at h hh
  nx _x v1 i1 at h hh
  have f1 := f0.add m1 i1 (a' := s.readU64 (arr + 8 * 2)) (listed us f0 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx _x t2 m2 at h hh
  nx _x v2 i2 at h hh
  have f2 := f1.add m2 i2 (a' := s.readU64 (arr + 8 * 0)) rfl rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a3 u3 g3 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g3
  nx _x t3 m3 at h hh
  nx _x v3 i3 at h hh
  have f3 := f2.add m3 i3 (a' := s.readU64 (arr + 8 * 4)) (listed us f2 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  nx a4 u4 g4 at h hh
  obtain ⟨rfl, rfl⟩ := load64_ok.mp g4
  nx _x t4 m4 at h hh
  nx _x v4 i4 at h hh
  have f4 := f3.add m4 i4 (a' := s.readU64 (arr + 8 * 1)) (listed us f3 e (by omega) (by decide)) rfl ⟨rfl, rfl, by simp, by simp⟩ (by omega)
  have r : Rest buf 328 512 v4 v4 := .refl
  nx _x x1 d1 at h hh
  have q1 : (buf + 336).toNat = buf.toNat + 336 := plus (by simp; omega)
  have r := r.wrote (stored8 d1) (by omega)
  nx k5 y2 g5 at h hh
  obtain ⟨-, rfl⟩ := load64_ok.mp g5
  nx _x y3 hd at h hh
  have r := r.wrote (head_ok hd (by omega)).2 (by omega)
  have head := (head_ok hd (by omega)).1
  refine send_guard (b := buf) (i := 104) (cnt := 4) (n := 328) us e top f4 r hh rfl (by simp) h head (fun y m => m.mono (by simp))
    fun p m => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, inp.acc 2 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, inp.acc 0 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, inp.acc 4 (by decide)⟩
  · exact ⟨⟨at_mem (by simp), fun z => by first | exact absurd rfl z | exact at_mem (by simp)⟩, inp.acc 1 (by decide)⟩

/-- **What an accepted `RefreshIfStale` leaves alone, and what it found.** Account 0 belongs to Core and has the length of a market,
    and account 3 is the price adapter. Every account of the list whose key is not that of account 0 keeps the bytes `Inside` it. -/
theorem refresh_spares {u : Unit} (h : refreshIfStale arr s = .ok u t) (inp : Input s arr 5) (stack : 1000 ≤ s.stackSp.toNat)
    (space : Spaced room s arr 5) (lens : Lengths room s arr 5) :
    Found s arr ∧ ∀ i : UInt64, i.toNat < 5 → nameOf s arr i ≠ nameOf s arr 0 → Same (role s arr i) s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by have := inp.low; have := inp.high; omega
  rw [refresh_split] at h
  obtain ⟨⟨m, b⟩, z, h1, h2⟩ := bind_ok.mp h
  obtain ⟨rfl, found, us⟩ := looked_ok h1 (by omega)
  have set := setting_ok h1
  refine ⟨found, fun i li ne => ?_⟩
  have low (y : UInt64) (ay : Account y) : Same y s z := fun b hb => us.mem b (by have := ay.1; have := hb.1; omega)
  have ai := inp.acc i li
  dsimp only at h2
  split at h2
  · obtain ⟨-, rfl⟩ := pure_ok.mp h2
    exact low _ ai
  · have names (j : UInt64) (lj : j.toNat < 5) : role z arr j = role s arr j := inp.same us.ran j lj
    have iz : Input z arr 5 := inp.keep us.ran
    rw [← names 0 (by decide)] at h2
    have g := new_round_guard iz (by have := us.room; omega) h2
    have rule := (housed_slots inp space lens).uses us set top
    refine (low _ ai).trans (g.spares room _ ai (fun y ⟨j, mj, q⟩ => ?_) (rule.sub ?_) fun y ⟨j, mj, q⟩ => ?_)
    · have lj : j.toNat < 5 := of_decide_eq_true (List.all_eq_true.mp (show [(2 : UInt64), 0, 4, 1].all (fun k => decide (k.toNat < 5)) = true by decide) j mj)
      rw [q, show z.readU64 (arr + 8 * j) = role s arr j from names j lj]; exact space j i lj li
    · rintro y ⟨j, mj, q⟩
      have lj : j.toNat < 5 := of_decide_eq_true (List.all_eq_true.mp (show [(2 : UInt64), 0, 4, 1].all (fun k => decide (k.toNat < 5)) = true by decide) j mj)
      exact ⟨j, lj, q.trans (names j lj)⟩
    · obtain rfl := List.mem_singleton.mp mj
      rw [q, show z.readU64 (arr + 8 * 0) = role s arr 0 from names 0 (by decide), (low _ ai).key ai (by decide),
        (low _ (inp.acc 0 (by decide))).key (inp.acc 0 (by decide)) (by decide)]
      exact ne

/-! ### Its call -/

/-- **`RefreshIfStale` runs the same if every call is refused** except those of the program at account 3 with data that are not
    empty and begin with 1. -/
theorem refresh_calls {Q : Calls} (inp : Input s arr 5) (stack : 1000 ≤ s.stackSp.toNat)
    (to : ∀ m i, i.progKeyPtr = role s arr 3 + 8 → CallSends.First 1 m i → Q m i) : Only Q (refreshIfStale arr) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  rw [refresh_split]
  refine only_bind ((quiet _ _).only _) fun x z h1 => ?_
  obtain ⟨m, b⟩ := x
  obtain ⟨-, -, us⟩ := looked_ok h1 (by omega)
  dsimp only
  split
  · exact (quiet _ _).only _
  · have r := us.room; have r' := us.low
    refine new_round_sends fun w m i hu _ key op => to m i ?_ op
    have q := slot_of (inp.keep us.ran) (by decide) (i := 3) (by decide)
    have word : memReadU64 w (arr + 8 * 3) = role z arr 3 :=
      read64_same (s := z) (t := { z with mem := w }) (by omega) fun x l _ => hu (by omega) x (by omega)
    rw [key, word, show role z arr 3 = role s arr 3 from inp.same us.ran 3 (by decide)]

end

end PerpUpG0004.LpRefreshed
