/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a call of one of the two programs leaves as it was, whatever the called program does.

  The runtime commits the writes of a successful call only inside the windows of the accounts that the call names as
  writable (`sysInvokeSignedC_preserves_non_writable`). `call_outside` turns that into places: a byte outside those
  windows is the same afterwards. One premise about the called programs is left, `Within`: the window for the data of a
  writable account ends within the room that the loader gave the account. The theorems for whole instructions ask it of
  the calls of their run only (`RunFits`).
-/
import PerpUpG0003.Steps
import PerpUpG0003.Orders
import PerpUpG0003.Payment

set_option autoImplicit false

namespace PerpUpG0004.CallFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment

/-! ### The windows of a call -/

/-- `y` is the account at `x`, or the two lie apart (`Aside`) and `y` ends before `x` begins if it lies below: its
    header and `room y` bytes of data. The loader lays accounts out like this with the length of the data at the entry
    and 10240 bytes more as `room` (`roomOf`). -/
def Beside (room : UInt64 → Nat) (y x : UInt64) : Prop :=
  Aside y x ∧ (y.toNat < x.toNat → y.toNat + 88 + room y ≤ x.toNat)

/-- The `n` accounts listed at `arr` lie beside each other. -/
def Spaced (room : UInt64 → Nat) (s : SvmState) (arr : UInt64) (n : Nat) : Prop :=
  ∀ i j : UInt64, i.toNat < n → j.toNat < n → Beside room (s.readU64 (arr + 8 * i)) (s.readU64 (arr + 8 * j))

theorem Spaced.of {room : UInt64 → Nat} {s t : SvmState} {arr : UInt64} {n : Nat} (h : Spaced room s arr n)
    (same : ∀ i : UInt64, i.toNat < n → t.readU64 (arr + 8 * i) = s.readU64 (arr + 8 * i)) : Spaced room t arr n :=
  fun i j li lj => by rw [same i li, same j lj]; exact h i j li lj

/-- The bytes of data that the loader has room for in the account at `y`: the length at the entry and 10240 more. -/
def roomOf (s : SvmState) (y : UInt64) : Nat := (s.readU64 (y + 80)).toNat + 10240

/-- The runtime commits data of an account that the call `inv`, made in the memory `m`, may write only inside a window that
    starts with the data. It is `maxLen` bytes long (`cpiWriteWindowOf`), at most `room` here, when the called program hands
    back the memory `after`. It bounds where the call can write, not the length of the account afterwards. The window
    depends on the runtime's mode, on whether the called program is linked; this asks it of both modes. The linked one has the
    larger window, so for a program that is not linked this asks more than its own window: it includes accounts of other
    owners, whose data such a program cannot write. -/
def Fits (room : UInt64 → Nat) (m : UInt64 → UInt8) (inv : CpiInvocation) (after : UInt64 → UInt8) : Prop :=
  ∀ info ∈ cpiActiveInfos m inv, ∀ (mode : CpiWritebackMode) (w : CpiWriteWindow),
    cpiWriteWindowOf m after inv info mode = some w → ∀ y : UInt64, w.lamportsPtr = y + 72 → w.maxLen.toNat ≤ room y

/-- Every call for which the called program returns success `Fits`, whoever makes it and in whatever memory, also if the
    runtime then refuses its writes. A PREMISE about called programs: `window_of` bounds the window by the length that the
    account has at the call and 10240 bytes, and this speaks of any memory, so also of one where the account is longer than
    it can become. In a run the runtime model refuses a call that lengthens a writable account to more than 10240 bytes above
    its length at the start of the instruction, but only if the state records that length (`growth_counts_from_start`). A
    call that keeps or shortens the current length passes that check, however long the account is. The theorems here neither
    ask for the record nor use it. -/
def Within (room : UInt64 → Nat) (s : SvmState) : Prop :=
  ∀ (m : UInt64 → UInt8) (inv : CpiInvocation), (s.cpiHandler m inv).1 = 0 → Fits room m inv (s.cpiHandler m inv).2

theorem Within.of {room : UInt64 → Nat} {s t : SvmState} (h : Within room s) (e : t.cpiHandler = s.cpiHandler) : Within room t := by
  intro m inv; rw [e]; exact h m inv

/-- The calls that the program called from `s` refuses, or that fit. -/
def Fitting (room : UInt64 → Nat) (s : SvmState) : Calls :=
  fun m inv => (s.cpiHandler m inv).1 = 0 → Fits room m inv (s.cpiHandler m inv).2

/-- **The premise about one run:** `f` from `s` has the same outcome if the called programs also refuse every call that does
    not fit (`guarded`), up to that change of the called programs in its final state. Calls that `f` does not make play no
    part, and neither do those that the runtime refuses anyway, if `f` fails with them. It does not say of every `f` that each
    call it makes fits: an `f` that ignores how a call ended meets it with any call (`run_fits_ignored`). -/
def RunFits {α : Type} (room : UInt64 → Nat) (f : SolanaM α) (s : SvmState) : Prop := Only (Fitting room s) f s

/-- The state `s` with called programs that also refuse what does not fit. They all are `Within`. -/
theorem within_guarded (room : UInt64 → Nat) (s : SvmState) : Within room (guarded (Fitting room s) s) := by
  intro m inv z
  by_cases q : Fitting room s m inv
  · have e : (guarded (Fitting room s) s).cpiHandler m inv = s.cpiHandler m inv := by
      simp only [guarded, q, ↓reduceIte]
    rw [e] at z ⊢
    exact q z
  · simp [guarded, q] at z

/-- The run is the same with those programs. -/
theorem RunFits.run {α : Type} {room : UInt64 → Nat} {f : SolanaM α} {s t : SvmState} {a : α} (h : RunFits room f s)
    (run : f s = .ok a t) : f (guarded (Fitting room s) s) = .ok a (guarded (Fitting room s) t) := by
  have e : f (guarded (Fitting room s) s) = outcome (guarded (Fitting room s)) (f s) := h
  rw [e, run]
  rfl

/-- Programs that are `Within` everywhere are so along every run. -/
theorem Within.run_fits {α : Type} {room : UInt64 → Nat} {s : SvmState} (h : Within room s) (f : SolanaM α) : RunFits room f s := by
  have same (t : SvmState) : guarded (Fitting room s) t = t := by
    have all : ∀ m inv, Fitting room s m inv := h
    simp only [guarded, all, ↓reduceIte]
  unfold RunFits Only
  rw [same]
  cases f s <;> simp only [outcome, same]

theorem call_accepted {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) :
    (s.cpiHandler s.mem (callOf s ix infos n seeds k)).1 = 0 := by
  unfold callOf
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i no
          simpa using no

theorem writeback_le (a b : UInt64) :
    (cpiWritebackDataLen a b).toNat ≤ a.toNat + 10240 ∧ (cpiWritebackDataLen a b).toNat ≤ 10485760 := by
  have more : (a + MAX_PERMITTED_DATA_INCREASE).toNat ≤ a.toNat + 10240 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_le _ _
  have capped : (cpiCappedDataLen a b).toNat ≤ a.toNat + 10240 := by
    unfold cpiCappedDataLen
    split
    · split
      · rename_i le
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) more
      · exact more
    · omega
  unfold cpiWritebackDataLen
  split
  · rename_i z
    exact ⟨capped, UInt64.le_iff_toNat_le.mp z⟩
  · rename_i no
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp no)
    exact ⟨by omega, Nat.le_refl _⟩

/-- An account info that the call may write names a writable account of the call by its key. -/
theorem writable_named {m : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} (h : cpiMetaAllowsWrite m inv info = true) :
    ∃ w ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, w.isWritable = true ∧ memEq32 m info.keyPtr w.pubkeyPtr = true := by
  unfold cpiMetaAllowsWrite at h
  split at h
  · cases h
  · obtain ⟨w, mine, both⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at both
    exact ⟨w, mine, both⟩

/-- **The window that the runtime gives a call**, with the account's own places and two bounds on its length that hold for
    every called program: the length at the call and 10240 bytes more, and 10 MiB. -/
theorem window_of {m after : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {mode : CpiWritebackMode} {w : CpiWriteWindow}
    (h : cpiWriteWindowOf m after inv info mode = some w) :
    cpiMetaAllowsWrite m inv info = true ∧
      (w.lamportsPtr = info.lamportsPtr ∧ w.ownerPtr = info.ownerPtr ∧ w.infoPtr = info.infoPtr ∧ w.dataPtr = info.dataPtr) ∧
      w.maxLen.toNat ≤ info.dataLen.toNat + 10240 ∧ w.maxLen.toNat ≤ 10485760 := by
  unfold cpiWriteWindowOf at h
  split at h
  · cases h
  · rename_i may
    cases h
    refine ⟨by simpa using may, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only
    split
    · exact writeback_le _ _
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- **What a successful call leaves as it was, derived from the runtime.** A byte of the accounts changes only between the
    owner and the end of the room for the data of an account that the call may write, if this one call `Fits`. The key of
    such an account is where the loader puts it, 8 bytes behind its start. -/
theorem call_outside {room : UInt64 → Nat} {P : UInt64 → Prop} {ix infos n seeds k rc a : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (fits : Fits room s.mem (callOf s ix infos n seeds k) (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2)
    (la : ACC_MEM_LO.toNat ≤ a.toNat)
    (l : Listing P (callOf s ix infos n seeds k))
    (out : ∀ y : UInt64, y.toNat < 2 ^ 62 → P y →
      (∃ w ∈ decodeCpiMetas s.mem (callOf s ix infos n seeds k).metasPtr (callOf s ix infos n seeds k).metasLen.toNat,
        w.isWritable = true ∧ memEq32 s.mem (y + 8) w.pubkeyPtr = true) →
      a.toNat < y.toNat + 40 ∨ y.toNat + 88 + room y ≤ a.toNat) : t.mem a = s.mem a := by
  have valid := (call_valid h).2
  apply (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ h).2 a
  show cpiAddrWritable s.mem (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 (callOf s ix infos n seeds k) a _ = false
  generalize (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 = after at fits ⊢
  generalize callOf s ix infos n seeds k = inv at l valid fits out ⊢
  rw [cpiAddrWritable, List.any_eq_false]
  intro info mine
  obtain ⟨cell, y, y1, y2, place, py⟩ := l info (cpiActiveInfos_mem mine)
  rw [cpiAccountInfosValid, Bool.and_eq_true] at valid
  have pin := List.all_eq_true.mp valid.1 info mine
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pin
  obtain ⟨⟨⟨-, p1⟩, p2⟩, p3⟩ := pin
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e72 : info.lamportsPtr.toNat = y.toNat + 72 := by rw [place]; exact plus (by simp; omega)
  have e8 : info.keyPtr = y + 8 := UInt64.toNat_inj.mp (by
    rw [p1, plus (by simp; omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega)
  have e40 : info.ownerPtr.toNat = y.toNat + 40 := by
    rw [p2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have e88 : info.dataPtr.toNat = y.toNat + 88 := by rw [p3, plus (by simp; omega)]; simp; omega
  have e80 : (info.lamportsPtr + 8).toNat = y.toNat + 80 := by rw [plus (by simp; omega)]; simp; omega
  have i16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := plus (by simp; omega)
  have off {q w : UInt64} (hq : a.toNat < q.toNat ∧ q.toNat + w.toNat ≤ 2 ^ 64 ∨ q.toNat + w.toNat ≤ a.toNat) : decide (a - q < w) = false :=
    decide_eq_false fun z => by
      have := UInt64.lt_iff_toNat_lt.mp z
      rw [UInt64.toNat_sub] at this
      have := a.toNat_lt; have := q.toNat_lt
      omega
  unfold cpiAccountWritable
  split
  · simp
  · rename_i w hw
    obtain ⟨may, ⟨q1, q2, q3, q4⟩, -, cap⟩ := window_of hw
    have named := writable_named may
    rw [e8] at named
    have outside := out y y2 py named
    have fit := fits info mine _ w hw y (by rw [q1, place])
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    have w0 : decide (a - w.dataPtr < w.maxLen) = false := by rw [q4]; exact off (by omega)
    have w1 : decide (a - w.lamportsPtr < 8) = false := by rw [q1]; exact off (by omega)
    have w2 : decide (a - w.ownerPtr < 32) = false := by rw [q2]; exact off (by omega)
    have w3 : decide (a - (w.lamportsPtr + 8) < 8) = false := by rw [q1]; exact off (by omega)
    have w4 : decide (a - (w.infoPtr + 16) < 8) = false := by rw [q3]; exact off (by omega)
    simp only [CpiWriteWindow.contains, w0, w1, w2, w3, w4, Bool.and_false, Bool.or_false, not_false_eq_true, Bool.false_eq_true]

/-! ### A distance alone is not enough -/

/-- The words of a memory with one serialized account at `0x400000008` that has 10256 bytes of data and is owned by the
    called program, and with a call on the stack that names it as writable. -/
def nearWords : List (UInt64 × UInt64) :=
  [(0x400000000, 1), (0x400000008, 0x100FF), (0x400000010, 9), (0x400000030, 5), (0x400000050, 1), (0x400000058, 10256),
   (0x200000000, 5), (0x200000100, 0x200000000), (0x200000108, 0x200000200), (0x200000110, 1), (0x200000118, 0x200000300),
   (0x200000200, 0x400000010), (0x200000208, 1), (0x200000400, 0x400000010), (0x200000408, 0x400000050), (0x200000410, 10256),
   (0x200000418, 0x400000060), (0x200000420, 0x400000030), (0x200000430, 0x100)]

/-- That memory, with a called program that accepts and writes a 7 to the byte 10248 of the account's data. -/
def near : SvmState where
  mem := nearWords.foldl (fun m w => memWriteU64 m w.1 w.2) (fun _ => 0)
  stackSp := 0x200000000
  cpiHandler := fun m _ => (0, fun a => if a = 0x400002868 then 7 else m a)

/-- **Why the premises ask for room and not for a distance.** The call succeeds and changes the first byte of the key of an
    "account" at `x`, 10328 bytes behind the account at `y` that it was given: `x` lies in the data of `y`. So no rule about
    calls can protect `x` at that distance. What excludes it here is that `x` is not `Beside` an account at `y` for any
    `room` that the call `Fits`. -/
theorem distance_is_not_enough :
    Account 0x400000008 ∧ Account 0x400002860 ∧ Aside 0x400000008 0x400002860 ∧
      (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 near = .ok 0 t ∧
        near.mem (0x400002860 + 8) = 0 ∧ t.mem (0x400002860 + 8) = 7) ∧
      ∀ room : UInt64 → Nat, Fitting room near near.mem (callOf near 0x200000100 0x200000400 1 0 0) →
        ¬ Beside room 0x400000008 0x400002860 := by
  refine ⟨by unfold Account; decide, by unfold Account; decide, by unfold Aside; decide, ?_, fun room fits beside => ?_⟩
  · have run : (match sysInvokeSignedC 0x200000100 0x200000400 1 0 0 near with
        | .ok rc t => rc == 0 && near.mem (0x400002860 + 8) == 0 && t.mem (0x400002860 + 8) == 7
        | .err _ _ => false) = true := by decide +kernel
    split at run
    · rename_i rc t e
      simp only [Bool.and_eq_true, beq_iff_eq] at run
      exact ⟨t, by rw [e, run.1.1], run.1.2, run.2⟩
    · cases run
  · have mine : (cpiActiveInfos near.mem (callOf near 0x200000100 0x200000400 1 0 0)).any (fun i =>
        match cpiWriteWindowOf near.mem (near.cpiHandler near.mem (callOf near 0x200000100 0x200000400 1 0 0)).2
          (callOf near 0x200000100 0x200000400 1 0 0) i .direct with
        | some w => w.lamportsPtr == 0x400000008 + 72 && w.maxLen == 10256
        | none => false) = true := by decide +kernel
    obtain ⟨info, member, q⟩ := List.any_eq_true.mp mine
    split at q
    · rename_i w hw
      simp only [Bool.and_eq_true, beq_iff_eq] at q
      have long := fits rfl info member _ w hw _ q.1
      rw [q.2] at long
      have ends := beside.2 (by decide)
      have a : (0x400000008 : UInt64).toNat = 0x400000008 := rfl
      have b : (0x400002860 : UInt64).toNat = 0x400002860 := rfl
      have c : (10256 : UInt64).toNat = 10256 := rfl
      omega
    · cases q

/-! ### What the premise bounds -/

/-- The memory of `near` with the account owned by another program than the called one, which accepts and hands back the words
    `after`, each with its address. `linked` are the programs that run in the runtime's committed mode, `entry` is the length
    that the state records for the account at the start of the instruction, if it records one. -/
def foreign (linked : List (List UInt8)) (entry : Option UInt64) (after : List (UInt64 × UInt64)) : SvmState where
  mem := memWriteU64 near.mem 0x400000030 6
  stackSp := 0x200000000
  linkedCalleeProgs := linked
  callerSlotOrigDataLens := fun y => if y = 0x400000008 then entry else none
  cpiHandler := fun m _ => (0, after.foldl (fun m w => memWriteU64 m w.1 w.2) m)

/-- The called program of `near`, as a linked one. -/
def linkedOne : List (List UInt8) := [5 :: List.replicate 31 0]

/-- The length `v`, handed back in both places that hold it: the entry of the call's account list and the account's header. -/
def lengths (v : UInt64) : List (UInt64 × UInt64) := [(0x200000410, v), (0x400000058, v)]

/-- For such a program the call fits a room of 20496 bytes, whatever it hands back: the account has 10256 bytes. -/
theorem foreign_fits (linked : List (List UInt8)) (entry : Option UInt64) (after : List (UInt64 × UInt64)) :
    Fits (fun _ => 20496) (foreign linked entry after).mem (callOf (foreign linked entry after) 0x200000100 0x200000400 1 0 0)
      ((foreign linked entry after).cpiHandler (foreign linked entry after).mem
        (callOf (foreign linked entry after) 0x200000100 0x200000400 1 0 0)).2 := by
  intro info mine mode w hw y _
  have all : (decodeCpiInfos (foreign [] none []).mem 0x200000400 1).all (fun i => i.dataLen == 10256) = true := by decide +kernel
  have long := List.all_eq_true.mp all info (cpiActiveInfos_mem mine)
  have bound := (window_of hw).2.2.1
  rw [eq_of_beq long] at bound
  exact bound

theorem refused {s : SvmState} (h : (match sysInvokeSignedC 0x200000100 0x200000400 1 0 0 s with
    | .ok _ _ => false | .err e _ => e == 1) = true) : ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 s = .err 1 t := by
  split at h
  · cases h
  · rename_i e t run; exact ⟨t, by rw [run, eq_of_beq h]⟩

theorem left_long {s : SvmState} {v : UInt64} (h : (match sysInvokeSignedC 0x200000100 0x200000400 1 0 0 s with
    | .ok rc t => rc == 0 && t.readU64 0x400000058 == v | .err _ _ => false) = true) :
    ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 s = .ok 0 t ∧ t.readU64 0x400000058 = v := by
  split at h
  · rename_i rc t run
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨t, by rw [run, h.1], h.2⟩
  · cases h

/-- **Two lengths that disagree are refused**, shown for one writable account of another owner: a called program that hands
    back 20497 only in the call's account list, or only in the account's header, is refused, linked or not. -/
theorem proposed_lengths_must_agree (p : UInt64) (place : p = 0x200000410 ∨ p = 0x400000058) :
    (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign [] none [(p, 20497)]) = .err 1 t) ∧
    (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne none [(p, 20497)]) = .err 1 t) := by
  rcases place with rfl | rfl
  · exact ⟨refused (by decide +kernel), refused (by decide +kernel)⟩
  · exact ⟨refused (by decide +kernel), refused (by decide +kernel)⟩

/-- **A proposed length is not a committed one.** The called program is not linked and hands back the length 20497 in both
    places for an account of another owner. The call succeeds and commits neither. It fits a room of 20496 bytes
    (`foreign_fits`). -/
theorem proposed_is_not_committed :
    ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign [] none (lengths 20497)) = .ok 0 t ∧
      t.readU64 0x200000410 = 10256 ∧ t.readU64 0x400000058 = 10256 := by
  have run : (match sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign [] none (lengths 20497)) with
      | .ok rc t => rc == 0 && t.readU64 0x200000410 == 10256 && t.readU64 0x400000058 == 10256
      | .err _ _ => false) = true := by decide +kernel
  split at run
  · rename_i rc t e
    simp only [Bool.and_eq_true, beq_iff_eq] at run
    exact ⟨t, by rw [e, run.1.1], run.1.2, run.2⟩
  · cases run

/-- **Growth counts from the start of the instruction.** The account has 10256 bytes at the call. If the state records that it
    started with 16, it has grown by 10240 already: a linked program may leave the length as it is, and one byte more is
    refused. -/
theorem growth_counts_from_start :
    (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne (some 16) (lengths 10256)) = .ok 0 t ∧
      t.readU64 0x400000058 = 10256) ∧
    ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne (some 16) (lengths 10257)) = .err 1 t :=
  ⟨left_long (by decide +kernel), refused (by decide +kernel)⟩

/-- **A window is not a length, where no length is recorded.** The call fits a room of 20496 bytes (`foreign_fits`). Without a
    recorded length a linked program may still leave the length 20497 in the header of another owner's account. With the
    record of 10256 bytes at the start it is refused. The premise says where a call can write; `Fits` and `Within` ask for no
    record. -/
theorem window_is_not_length :
    (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne none (lengths 20497)) = .ok 0 t ∧
      t.readU64 0x400000058 = 20497) ∧
    ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne (some 10256) (lengths 20497)) = .err 1 t :=
  ⟨left_long (by decide +kernel), refused (by decide +kernel)⟩

/-- A step that ignores how its call ended meets `RunFits` with any called program: the premise is about the outcome. -/
theorem run_fits_ignored (room : UInt64 → Nat) (ix infos n seeds k : UInt64) (s : SvmState) :
    RunFits room (fun x => match sysInvokeSignedC ix infos n seeds k x with
      | .ok _ _ => .ok () x
      | .err _ _ => .ok () x) s := by
  unfold RunFits Only
  dsimp only
  split <;> split <;> rfl

/-! ### What a stretch of the program leaves as it was -/

/-- From `s` to `t`, with calls that are given accounts of `K` only: the stack in use keeps its bytes, at most `k` more
    bytes of stack are taken and the called programs are the same. If the calls are `Within` some `room`, then every
    account beside all of `K` keeps the bytes `Inside` it, and every account that is one of `K` or beside them keeps its
    key. -/
structure Frame (K : UInt64 → Prop) (k : Nat) (s t : SvmState) : Prop where
  stack : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  handler : t.cpiHandler = s.cpiHandler
  keeps : ∀ {room : UInt64 → Nat} (x : UInt64), Account x → (∀ y, K y → y ≠ x ∧ Beside room y x) → Within room s →
    ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  keys : ∀ {room : UInt64 → Nat} (x : UInt64), Account x → (∀ y, K y → Beside room y x) → Within room s →
    ∀ a : UInt64, x.toNat + 8 ≤ a.toNat → a.toNat < x.toNat + 40 → t.mem a = s.mem a

theorem Frame.refl (K : UInt64 → Prop) (s : SvmState) : Frame K 0 s s :=
  ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Frame.trans {K : UInt64 → Prop} {j k : Nat} {s t u : SvmState} (a : Frame K j s t) (b : Frame K k t u) : Frame K (j + k) s u :=
  ⟨fun x h l => (b.stack x (Nat.le_trans a.low h) l).trans (a.stack x h l), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega,
    b.handler.trans a.handler, fun x ax k r y hy => (b.keeps x ax k (r.of a.handler) y hy).trans (a.keeps x ax k r y hy),
    fun x ax k r y l h => (b.keys x ax k (r.of a.handler) y l h).trans (a.keys x ax k r y l h)⟩

theorem Frame.more {K : UInt64 → Prop} {j k : Nat} {s t : SvmState} (a : Frame K j s t) (h : j ≤ k) : Frame K k s t :=
  ⟨a.stack, a.low, Nat.le_trans a.room (by omega), a.handler, a.keeps, a.keys⟩

theorem Frame.mono {K L : UInt64 → Prop} {k : Nat} {s t : SvmState} (a : Frame K k s t) (h : ∀ y, K y → L y) : Frame L k s t :=
  ⟨a.stack, a.low, a.room, a.handler, fun x ax n => a.keeps x ax fun y m => n y (h y m),
    fun x ax n => a.keys x ax fun y m => n y (h y m)⟩

/-- Steps that write to new stack only and call nobody. -/
theorem Frame.of_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : t.cpiHandler = s.cpiHandler)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Frame K k s t :=
  ⟨fun a h _ => u.mem a h, u.low, u.room, e, fun x ax _ _ a ha => u.mem a (by have := ax.1; have := ha.1; omega),
    fun x ax _ _ a l _ => u.mem a (by have := ax.1; omega)⟩

/-- A word on the stack that was in use. -/
theorem Frame.word {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (f : Frame K k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat)
    (l : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : t.readU64 p = s.readU64 p := by
  have : ACC_MEM_LO.toNat = 0x400000000 := rfl
  exact read64_same (by omega) (fun x a b => f.stack x (Nat.le_trans h a) (by omega))

/-- The key of an account that the calls were given, or that lies beside all of them. -/
theorem Frame.key {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {room : UInt64 → Nat} (f : Frame K k s t) {x : UInt64} (ax : Account x)
    (beside : ∀ y, K y → Beside room y x) (rule : Within room s) : readPubkey t (x + 8) = readPubkey s (x + 8) := by
  have big := ax.2
  have e8 : (x + 8).toNat = x.toNat + 8 := plus (by simp; omega)
  exact key_same (by omega) fun b y z => f.keys x ax beside rule b (by omega) (by omega)

/-- The bytes `Inside` the account at `x` are in `t` as they were in `s`: the header without the lamports, and the first
    4,104 bytes of data. -/
def Same (x : UInt64) (s t : SvmState) : Prop := ∀ a : UInt64, Inside x a → t.mem a = s.mem a

theorem Same.refl (x : UInt64) (s : SvmState) : Same x s s := fun _ _ => rfl
theorem Same.trans {x : UInt64} {s t u : SvmState} (a : Same x s t) (b : Same x t u) : Same x s u :=
  fun y h => (b y h).trans (a y h)

/-- A word of the data of an account that is as it was. -/
theorem Same.word {x o : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) (l : o.toNat ≤ 4096) :
    t.readU64 (x + 88 + o) = s.readU64 (x + 88 + o) := by
  have big := a.2
  have e1 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  have e : (x + 88 + o).toNat = x.toNat + 88 + o.toNat := by rw [plus (by omega), e1]
  exact read64_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-- A key in the header of an account that is as it was. -/
theorem Same.key {x o : UInt64} {s t : SvmState} (h : Same x s t) (a : Account x) (l : o.toNat + 32 ≤ 72) :
    readPubkey t (x + o) = readPubkey s (x + o) := by
  have big := a.2
  have e : (x + o).toNat = x.toNat + o.toNat := plus (by omega)
  exact key_same (by omega) fun b y z => h b ⟨by omega, by omega, by omega⟩

/-! ### One call -/

/-- **A call that goes out of a block on the stack is framed by the accounts laid into the block.** `f` are those accounts,
    `w` what was written into the rest of the block afterwards. What the instruction says does not matter. -/
theorem send_frame {K : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (high : ∀ a ∈ l, K a.1 ∧ Account a.1) : Frame K size s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have all := f.only.trans w
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows : Rows u (b + 40) (b + i) l := rows_keep w l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨z, rfl⟩ := require_ok.mp z0
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by have := us.low; omega) fun a m => (high a m).2
  have handled : t.cpiHandler = s.cpiHandler := (call_handler call).trans same
  refine ⟨fun x h k => (call_keeps call k fun info m => ?_).trans (use.mem x h), ?_, ?_, handled, fun x ax apart rule a ha => ?_,
    fun x ax beside rule a l h => ?_⟩
  · change info ∈ decodeCpiInfos u.mem (b + i) cnt.toNat at m
    rw [hn] at m
    obtain ⟨a, m1, m2, m3, m4⟩ := rows_infos _ rows (by omega) info m
    have up := (high a m1).2
    have u1 := up.1; have u2 := up.2
    have e72 : (a.1 + 72).toNat = a.1.toNat + 72 := plus (by simp; omega)
    rw [m2]
    have := us.low
    omega
  · rw [(call_recorded call (eq_of_beq z)).2]; exact use.low
  · rw [(call_recorded call (eq_of_beq z)).2]; exact use.room
  · refine (call_outside call (rule.of same _ _ (call_accepted call)) (by have := ax.1; have := ha.1; omega) listing fun y _ m _ => ?_).trans
      (use.mem a (by have := ax.1; have := ha.1; omega))
    obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
    obtain ⟨ne, aside, ends⟩ := apart _ (high p m1).1
    have h1 := ha.1; have h2 := ha.2.1
    rcases aside with rfl | c | c
    · exact absurd rfl ne
    · exact Or.inr (Nat.le_trans (ends (by omega)) h1)
    · exact Or.inl (by omega)
  · refine (call_outside call (rule.of same _ _ (call_accepted call)) (by have := ax.1; omega) listing fun y _ m _ => ?_).trans (use.mem a (by have := ax.1; omega))
    obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
    obtain ⟨aside, ends⟩ := beside _ (high p m1).1
    rcases aside with e | c | c
    · exact Or.inl (by rw [e]; omega)
    · exact Or.inr (by have := ends (by omega); omega)
    · exact Or.inl (by omega)

/-- The same call as `send_frame`, for an account that the block lists as read only, or not at all: it keeps the bytes
    `Inside` it. The head of the call names the list in the block, and the key of `x` is not that of a writable account. -/
theorem send_reads {room : UInt64 → Nat} {s s0 s1 u t : SvmState} {b i cnt seeds q P d len x : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (ax : Account x) (high : ∀ a ∈ l, Beside room a.1 x ∧ Account a.1)
    (rule : Within room s)
    (quiet : ∀ a ∈ l, a.2.1 ≠ 0 → readPubkey s (x + 8) ≠ readPubkey s (a.1 + 8)) : Same x s t := by
  intro a ha
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨c1, c2, c3⟩ := c
  have b40 : (b + 40).toNat = b.toNat + 40 := plus (n := 40) (by simp; omega)
  have bi : (b + i).toNat = b.toNat + i.toNat := plus (by omega)
  have all := f.only.trans w
  have use : Uses size s u := ⟨fun x k => (all.mem x (by omega)).trans (us.mem x k), by rw [all.sp]; exact us.low,
    by rw [all.sp]; exact us.room, all.calls.trans us.calls⟩
  have rows : Rows u (b + 40) (b + i) l := rows_keep w l f.rows (by omega) (by omega) (fun x h => by omega) (fun x h => by omega)
  obtain ⟨rc, t', call, z0⟩ := bind_ok.mp run
  obtain ⟨-, rfl⟩ := require_ok.mp z0
  have listing := rows_listing (q := q) (seeds := seeds) rows hn (by have := us.low; omega) fun a m => (high a m).2
  have key (y : UInt64) (ay : Account y) : readPubkey u (y + 8) = readPubkey s (y + 8) := by
    have y1 := ay.1; have y2 := ay.2
    have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
    exact use.key (by omega) (by omega)
  have metas : decodeCpiMetas u.mem (callOf u b (b + i) cnt seeds q).metasPtr (callOf u b (b + i) cnt seeds q).metasLen.toNat = l.map seen := by
    have e1 : (callOf u b (b + i) cnt seeds q).metasPtr = b + 40 := head.2.1
    have e2 : (callOf u b (b + i) cnt seeds q).metasLen = cnt := head.2.2.1
    rw [e1, e2, hn]
    exact rows_metas _ rows
  refine (call_outside call (rule.of same _ _ (call_accepted call)) (by have := ax.1; have := ha.1; omega) listing fun y _ m named => ?_).trans
    (use.mem a (by have := ax.1; have := ha.1; omega))
  obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨aside, ends⟩, -⟩ := high p m1
  have h1 := ha.1; have h2 := ha.2.1
  rcases aside with e | c | c
  · exfalso
    obtain ⟨w, mine, writable, z⟩ := named
    rw [metas] at mine
    obtain ⟨p', m2, rfl⟩ := List.mem_map.mp mine
    refine quiet p' m2 (by simpa [seen] using writable) ?_
    rw [← key x ax, ← key p'.1 (high p' m2).2, ← e]
    exact (memEq32_iff ..).mp z
  · exact Or.inr (Nat.le_trans (ends (by omega)) h1)
  · exact Or.inl (by omega)

/-- From `s` to `t`, through a call that was given accounts of `K` only and may write those of `W` only: an account whose key
    is none of those of `W` keeps the bytes `Inside` it, also if the call names it as read only. -/
def Spared (K W : UInt64 → Prop) (s t : SvmState) : Prop :=
  ∀ (room : UInt64 → Nat) (x : UInt64), Account x → (∀ y, K y → Beside room y x) → Within room s →
    (∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x s t

/-- The same call as `send_frame`, for all accounts that the block does not name as writable. -/
theorem send_spares {K W : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q P d len : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : u.cpiHandler = s.cpiHandler)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (high : ∀ a ∈ l, K a.1 ∧ Account a.1) (writes : ∀ a ∈ l, a.2.1 ≠ 0 → W a.1) :
    Spared K W s t := fun _ _ ax beside rule others =>
  send_reads us e top f w same hn c run head ax (fun a m => ⟨beside _ (high a m).1, (high a m).2⟩) rule
    fun a m z => others _ (writes a m z)

/-! ### Writing into a block -/

/-- A stored word, as a write into its eight bytes. -/
theorem stored64 {p o v : UInt64} {u : Unit} {s t : SvmState} (h : storeU64 p o v s = .ok u t) (w : (p + o).toNat + 8 < 2 ^ 64) :
    Wrote (p + o).toNat 8 s t := store64_ok.mp h ▸ wrote64 s w

/-- A stored half word, as a write into its four bytes. -/
theorem stored32 {p o : UInt64} {v : UInt32} {u : Unit} {s t : SvmState} (h : storeU32 p o v s = .ok u t) (w : (p + o).toNat + 4 < 2 ^ 64) :
    Wrote (p + o).toNat 4 s t := store32_ok.mp h ▸ wrote32 s w

/-- A stored byte, as a write into its one byte. -/
theorem stored8 {p o : UInt64} {v : UInt8} {u : Unit} {s t : SvmState} (h : storeU8 p o v s = .ok u t) :
    Wrote (p + o).toNat 1 s t := store8_ok.mp h ▸ wrote8 s

/-- `t` came from `s` by writing into the `n` bytes at `b`, outside `[40, m)`, without a call. -/
abbrev Rest (b : UInt64) (m n : Nat) (s t : SvmState) : Prop :=
  Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + m ≤ x ∧ x < b.toNat + n) s t

theorem Rest.refl {b : UInt64} {m n : Nat} {s : SvmState} : Rest b m n s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Rest.wrote {b : UInt64} {m n a k : Nat} {s t u : SvmState} (r : Rest b m n s t) (w : Wrote a k t u)
    (h : b.toNat + m ≤ a ∧ a + k ≤ b.toNat + n ∨ b.toNat ≤ a ∧ a + k ≤ b.toNat + 40) : Rest b m n s u :=
  ⟨fun x z => (w.mem x (by omega)).trans (r.mem x z), w.sp.trans r.sp, w.calls.trans r.calls⟩

/-- Writes outside a longer block are writes outside a shorter one. -/
theorem Rest.lower {b : UInt64} {m m' n : Nat} {s t : SvmState} (r : Rest b m n s t) (l : m' ≤ m) : Rest b m' n s t :=
  ⟨fun x z => r.mem x fun q => z (by omega), r.sp, r.calls⟩

theorem copy_wrote {p o src : UInt64} {n : Nat} {u : Unit} {s t : SvmState} (h : pubkeyCopy (p + o) src s = .ok u t)
    (l : o.toNat + 32 ≤ n) (w : p.toNat + n < 2 ^ 64) : Wrote p.toNat n s t := by
  have raw {q v : UInt64} {x : SvmState} {y : Unit} {z : SvmState} : rawStoreU64 q v x = .ok y z ↔ z = x.writeU64 q v := put64_ok
  simp only [pubkeyCopy, bind_ok, raw64_ok, raw] at h
  obtain ⟨_, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, _, _, rfl, _, _, ⟨-, rfl⟩, rfl⟩ := h
  have e (k : UInt64) (lk : k.toNat ≤ 24) : (p + o + k).toNat = p.toNat + o.toNat + k.toNat := by
    have e1 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
    rw [plus (by omega), e1]
  have e0 : (p + o).toNat = p.toNat + o.toNat := plus (by omega)
  have e8 := e 8 (by decide); have e16 := e 16 (by decide); have e24 := e 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  have st (x : SvmState) (q v : UInt64) (a : p.toNat ≤ q.toNat) (b : q.toNat + 8 ≤ p.toNat + n) : Wrote p.toNat n x (x.writeU64 q v) :=
    (wrote64 x (by omega)).wide a (by omega)
  exact ((st _ _ _ (by omega) (by omega)).also (st _ _ _ (by omega) (by omega))).also
    ((st _ _ _ (by omega) (by omega)).also (st _ _ _ (by omega) (by omega)))

theorem load8_same {p o : UInt64} {b : UInt8} {s t : SvmState} (h : loadU8 p o s = .ok b t) : t = s := (load8_ok.mp h).2
theorem load64_same {p o v : UInt64} {s t : SvmState} (h : loadU64 p o s = .ok v t) : t = s := (load64_ok.mp h).2

/-- One step of a block: names what it returns, the state after it and its equation, and carries `hh`, that the called
    programs are still the same. -/
macro "nx " x:ident u:ident e:ident " at " h:ident hh:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨$x:ident, $u:ident, $e:ident, $h:ident⟩ := next; replace $hh := (handler_ok $e).trans $hh))

end PerpUpG0004.CallFrame
