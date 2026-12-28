/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  What a call of one of the two programs leaves as it was, whatever the called program does.

  The runtime commits the writes of a successful call only inside the windows of the accounts that the call names as
  writable (`sysInvokeSignedC_preserves_non_writable`). `call_outside` turns that into places: a byte outside those
  windows is the same afterwards. The window for the data of a writable account ends within the room of the account
  (`sized_fits`). That follows from the runtime's rule about growth and from what the state says about its accounts
  (`Housed`): it records the length with which each was serialized, none is longer by more than 10240 bytes, and so many
  fit its room. Every accepted call keeps that (`call_housed`), so it is asked of the state in which a run begins only.
-/
import LeanSVM.Verify.World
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

/-- What an accepted call went through: the check of the data lengths, and the commit of the bytes in its windows only. -/
theorem call_checked {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) :
    let inv := callOf s ix infos n seeds k
    let after := (s.cpiHandler s.mem inv).2
    cpiDataLensValid s.mem after inv (cpiActiveInfos s.mem inv) = true ∧
      t.mem = fun a => if ((cpiActiveInfos s.mem inv).filterMap (cpiWriteWindowOf s.mem after inv · (cpiModeOf s inv))).any
          (·.contains a)
        then after a else s.mem a := by
  unfold sysInvokeSignedC at h
  unfold callOf
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i valid
              split at h
              · cases h
              · cases h
                exact ⟨by simpa using valid, rfl⟩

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

/-- The window of an account at `y` does not reach a byte before its owner or behind its room, if it ends in that room. The
    places are those that the runtime checks. -/
theorem window_misses {m after : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {mode : CpiWritebackMode}
    {w : CpiWriteWindow}
    {y a : UInt64} {n : Nat} (pin : cpiAccountInfoPinned info = true) (hw : cpiWriteWindowOf m after inv info mode = some w)
    (cell : info.infoPtr.toNat + 56 ≤ ACC_MEM_LO.toNat) (y1 : ACC_MEM_LO.toNat ≤ y.toNat) (y2 : y.toNat < 2 ^ 62)
    (place : info.lamportsPtr = y + 72) (fit : w.maxLen.toNat ≤ n) (la : ACC_MEM_LO.toNat ≤ a.toNat)
    (out : a.toNat < y.toNat + 40 ∨ y.toNat + 88 + n ≤ a.toNat) : w.contains a = false := by
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pin
  obtain ⟨⟨⟨-, -⟩, p2⟩, p3⟩ := pin
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e72 : info.lamportsPtr.toNat = y.toNat + 72 := by rw [place]; exact plus (by simp; omega)
  have e40 : info.ownerPtr.toNat = y.toNat + 40 := by
    rw [p2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  have e88 : info.dataPtr.toNat = y.toNat + 88 := by rw [p3, plus (by simp; omega)]; simp; omega
  have e80 : (info.lamportsPtr + 8).toNat = y.toNat + 80 := by rw [plus (by simp; omega)]; simp; omega
  have i16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := plus (by simp; omega)
  have off {q w : UInt64} (hq : a.toNat < q.toNat ∧ q.toNat + w.toNat ≤ 2 ^ 64 ∨ q.toNat + w.toNat ≤ a.toNat) : decide (a - q < w)
      = false :=
    decide_eq_false fun z => by
      have := UInt64.lt_iff_toNat_lt.mp z
      rw [UInt64.toNat_sub] at this
      have := a.toNat_lt; have := q.toNat_lt
      omega
  obtain ⟨-, ⟨q1, q2, q3, q4⟩, -, cap⟩ := window_of hw
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have w0 : decide (a - w.dataPtr < w.maxLen) = false := by rw [q4]; exact off (by omega)
  have w1 : decide (a - w.lamportsPtr < 8) = false := by rw [q1]; exact off (by omega)
  have w2 : decide (a - w.ownerPtr < 32) = false := by rw [q2]; exact off (by omega)
  have w3 : decide (a - (w.lamportsPtr + 8) < 8) = false := by rw [q1]; exact off (by omega)
  have w4 : decide (a - (w.infoPtr + 16) < 8) = false := by rw [q3]; exact off (by omega)
  simp only [CpiWriteWindow.contains, w0, w1, w2, w3, w4, Bool.and_false, Bool.or_false]

theorem call_pinned {ix infos n seeds k rc : UInt64} {s t : SvmState} (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    {info : CpiAccountInfo}
    (mine : info ∈ cpiActiveInfos s.mem (callOf s ix infos n seeds k)) : cpiAccountInfoPinned info = true := by
  have valid := (call_valid h).2
  rw [cpiAccountInfosValid, Bool.and_eq_true] at valid
  exact List.all_eq_true.mp valid.1 info mine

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
  have pinned := fun info mine => call_pinned (info := info) h mine
  apply (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ h).2 a
  show cpiAddrWritable s.mem (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 (callOf s ix infos n seeds k) a _ = false
  generalize (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 = after at fits ⊢
  generalize callOf s ix infos n seeds k = inv at l pinned fits out ⊢
  rw [cpiAddrWritable, List.any_eq_false]
  intro info mine
  obtain ⟨cell, y, y1, y2, place, py⟩ := l info (cpiActiveInfos_mem mine)
  have pin := pinned info mine
  have p1 := pin
  simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at p1
  have p1 := p1.1.1.2
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e72 : info.lamportsPtr.toNat = y.toNat + 72 := by rw [place]; exact plus (by simp; omega)
  have e8 : info.keyPtr = y + 8 := UInt64.toNat_inj.mp (by
    rw [p1, plus (by simp; omega), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega)
  unfold cpiAccountWritable
  split
  · simp
  · rename_i w hw
    obtain ⟨may, ⟨q1, -⟩, -⟩ := window_of hw
    have named := writable_named may
    rw [e8] at named
    rw [window_misses pin hw cell y1 y2 place (fits info mine _ w hw y (by rw [q1, place])) la (out y y2 py named)]
    simp

/-! ### The room of an account, from the runtime's rule about growth

  An accepted call that lengthens a writable account leaves it at most 10240 bytes longer than the length that the state
  records for it. -/

/-- The state records that the account at `y` was serialized with `o` bytes of data. By its header it has at most 10240
    more now, and so many fit its room. -/
def Sized (room : UInt64 → Nat) (s : SvmState) (y : UInt64) : Prop :=
  ∃ o, s.callerSlotOrigDataLens y = some o ∧ (s.readU64 (y + 80)).toNat ≤ o.toNat + 10240 ∧ o.toNat + 10240 ≤ room y

/-- What the check of the lengths says about a writable account with a recorded length. -/
theorem lens_of {m after : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {l : List CpiAccountInfo} {y o : UInt64}
    (valid : cpiDataLensValid m after inv l = true) (mine : info ∈ l) (may : cpiMetaAllowsWrite m inv info = true)
    (place : info.lamportsPtr = y + 72) (orig : inv.callerSlotOrigDataLens y = some o) :
    info.dataLen = memReadU64 m (y + 80) ∧ memReadU64 after (info.infoPtr + 16) = memReadU64 after (y + 80) ∧
      (memReadU64 after (info.infoPtr + 16) ≤ info.dataLen ∨ (memReadU64 after (info.infoPtr + 16)).toNat ≤ o.toNat + 10240) := by
  have v := List.all_eq_true.mp valid info mine
  have e8 : info.lamportsPtr + 8 = y + 80 := by rw [place, UInt64.add_assoc]; rfl
  have e0 : info.lamportsPtr - ABI.accLamportsOffset = y := by rw [place]; exact UInt64.add_sub_cancel _ _
  have ten : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  simp only [may, Bool.not_true, Bool.false_eq_true, ite_false] at v
  split at v
  · cases v
  · rename_i grown
    have g : cpiGrowthOk inv info (memReadU64 after (info.infoPtr + 16)) = true := by simpa using grown
    unfold cpiGrowthOk at g
    rw [e0, orig] at g
    simp only [Bool.or_eq_true, decide_eq_true_eq, ten] at g
    rw [e8] at v
    split at v
    · simp only [Bool.and_eq_true, beq_iff_eq] at v
      exact ⟨v.1, v.2, g⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at v
      exact ⟨v.1.1.1.1, v.1.1.2, g⟩

theorem writeback_new {a b : UInt64} {n : Nat} (ha : a.toNat ≤ n) (hb : b ≤ a ∨ b.toNat ≤ n) : (cpiWritebackDataLen a b).toNat ≤
    n := by
  have c : (cpiCappedDataLen a b).toNat ≤ n := by
    unfold cpiCappedDataLen
    split
    · rename_i gt
      have bn : b.toNat ≤ n := hb.elim (fun x => absurd gt (UInt64.not_lt.mpr x)) id
      split
      · exact bn
      · rename_i no
        have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp no); omega
    · exact ha
  unfold cpiWritebackDataLen
  split
  · exact c
  · rename_i no
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp no); omega

/-- **An accepted call fits**, in both modes of the runtime and whatever the called program does, if every account that it may
    write is `Sized`. -/
theorem call_fits {room : UInt64 → Nat} {ix infos n seeds k rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t)
    (sized : ∀ info ∈ cpiActiveInfos s.mem (callOf s ix infos n seeds k), cpiMetaAllowsWrite s.mem (callOf s ix infos n seeds k)
        info = true →
      ∀ y : UInt64, info.lamportsPtr = y + 72 → Sized room s y) :
    Fits room s.mem (callOf s ix infos n seeds k) (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 := by
  obtain ⟨valid, -⟩ := call_checked h
  intro info mine mode w hw y place
  unfold cpiWriteWindowOf at hw
  split at hw
  · cases hw
  · rename_i may
    have may : cpiMetaAllowsWrite s.mem (callOf s ix infos n seeds k) info = true := by simpa using may
    cases hw
    dsimp only at place ⊢
    obtain ⟨o, orig, now, fit⟩ := sized info mine may y place
    obtain ⟨len, -, new⟩ := lens_of valid mine may place (o := o) orig
    split
    · exact Nat.le_trans (writeback_new (by rw [len]; exact now) new) fit
    · exact Nat.zero_le _

/-- **And it keeps the account at `y` `Sized`**, if the window of no other account covers the length in its header. -/
theorem call_sized {room : UInt64 → Nat} {ix infos n seeds k rc y : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (ay : Account y) (sized : Sized room s y)
    (alone : ∀ info ∈ cpiActiveInfos s.mem (callOf s ix infos n seeds k), info.lamportsPtr ≠ y + 72 → ∀ w,
      cpiWriteWindowOf s.mem (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 (callOf s ix infos n seeds k) info
        (cpiModeOf s (callOf s ix infos n seeds k)) = some w →
      ∀ a : UInt64, y.toNat + 80 ≤ a.toNat → a.toNat < y.toNat + 88 → w.contains a = false) : Sized room t y := by
  have lens := setting_record (call_setting h)
  obtain ⟨valid, mem⟩ := call_checked h
  obtain ⟨o, orig, now, fit⟩ := sized
  refine ⟨o, by rw [lens]; exact orig, ?_, fit⟩
  have big := ay.2
  have e80 : (y + 80).toNat = y.toNat + 80 := plus (by simp; omega)
  have orig' : (callOf s ix infos n seeds k).callerSlotOrigDataLens y = some o := orig
  generalize callOf s ix infos n seeds k = inv at valid mem alone orig'
  generalize (s.cpiHandler s.mem inv).2 = after at valid mem alone
  by_cases c : ∃ info ∈ cpiActiveInfos s.mem inv, info.lamportsPtr = y + 72 ∧
      ∃ w, cpiWriteWindowOf s.mem after inv info (cpiModeOf s inv) = some w ∧ w.isOwned = true
  · obtain ⟨info, mine, place, w, hw, owned⟩ := c
    have lp : w.lamportsPtr + 8 = y + 80 := by rw [(window_of hw).2.1.1, place, UInt64.add_assoc]; rfl
    obtain ⟨len, same, new⟩ := lens_of valid mine (window_of hw).1 place orig'
    have word : t.readU64 (y + 80) = memReadU64 after (y + 80) := by
      refine read64_same (s := { s with mem := after }) (by omega) fun a a1 a2 => ?_
      have inside : ((cpiActiveInfos s.mem inv).filterMap (cpiWriteWindowOf s.mem after inv · (cpiModeOf s inv))).any (·.contains a)
          = true := by
        refine List.any_eq_true.mpr ⟨w, List.mem_filterMap.mpr ⟨info, mine, hw⟩, ?_⟩
        have near : a - (y + 80) < 8 := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a1)]
          simp; omega
        simp [CpiWriteWindow.contains, owned, lp, near]
      rw [mem]
      simp only [inside, ite_true]
    rw [word, ← same]
    rcases new with le | le
    · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) (by rw [len]; exact now)
    · exact le
  · have word : t.readU64 (y + 80) = s.readU64 (y + 80) := by
      refine read64_same (by omega) fun a a1 a2 => ?_
      have outside : ((cpiActiveInfos s.mem inv).filterMap (cpiWriteWindowOf s.mem after inv · (cpiModeOf s inv))).any
          (·.contains a) = false := by
        rw [List.any_eq_false]
        intro w hw
        obtain ⟨info, mine, hw⟩ := List.mem_filterMap.mp hw
        by_cases place : info.lamportsPtr = y + 72
        · have no : w.isOwned = false := by
            cases e : w.isOwned
            · rfl
            · exact absurd ⟨info, mine, place, w, hw, e⟩ c
          have lp : w.lamportsPtr = y + 72 := (window_of hw).2.1.1.trans place
          have e72 : (y + 72).toNat = y.toNat + 72 := plus (by simp; omega)
          have far : ¬ (a - (y + 72) < 8) := by
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e72]
            simp; omega
          simp [CpiWriteWindow.contains, no, lp, far]
        · simp [alone info mine place w hw a (by omega) (by omega)]
      rw [mem]
      simp only [outside, Bool.false_eq_true, ite_false]
    rw [word]; exact now

/-- **What a run needs to know of the accounts of `K`:** they are where the runtime puts accounts, they lie `Beside` each
    other, and each is `Sized`. It says nothing about the called programs. -/
structure Housed (room : UInt64 → Nat) (K : UInt64 → Prop) (s : SvmState) : Prop where
  accounts : ∀ y, K y → Account y
  beside : ∀ y x, K y → K x → Beside room y x
  sized : ∀ y, K y → Sized room s y

theorem Housed.sub {room : UInt64 → Nat} {K L : UInt64 → Prop} {s : SvmState} (h : Housed room L s)
    (sub : ∀ y, K y → L y) : Housed room K s :=
  ⟨fun y m => h.accounts y (sub y m), fun y x m n => h.beside y x (sub y m) (sub x n), fun y m => h.sized y (sub y m)⟩

/-- Steps that keep the recorded lengths and the length in the header. -/
theorem Sized.moved {room : UInt64 → Nat} {s t : SvmState} {y : UInt64} (h : Sized room s y) (e : settingOf t = settingOf s)
    (same : t.readU64 (y + 80) = s.readU64 (y + 80)) : Sized room t y := by
  obtain ⟨o, orig, now, fit⟩ := h
  exact ⟨o, by rw [setting_record e]; exact orig, by rw [same]; exact now, fit⟩

/-- Steps that write below the accounts only. -/
theorem Sized.low {room : UInt64 → Nat} {s t : SvmState} {y : UInt64} (h : Sized room s y) (ay : Account y)
    (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Sized room t y :=
  h.moved e <| by
    have a1 := ay.1; have a2 := ay.2
    have e80 : (y + 80).toNat = y.toNat + 80 := plus (by simp; omega)
    exact read64_same (by omega) fun a l _ => mem a (by omega)

/-- Writes of the program itself into the data of the account at `p`. -/
theorem Sized.data {room : UInt64 → Nat} {s t : SvmState} {p y : UInt64} (h : Sized room s y) (ay : Account y) (aside : Aside p y)
    (e : settingOf t = settingOf s) (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
        : Sized room t y :=
  h.moved e <| by
    have a1 := ay.1; have a2 := ay.2
    have e80 : (y + 80).toNat = y.toNat + 80 := plus (by simp; omega)
    refine read64_same (by omega) fun a l h => far a ?_
    rcases aside with q | q | q
    · subst q; omega
    · omega
    · omega

theorem Housed.moved {room : UInt64 → Nat} {K : UInt64 → Prop} {s t : SvmState} (h : Housed room K s)
    (e : settingOf t = settingOf s)
    (same : ∀ y, K y → t.readU64 (y + 80) = s.readU64 (y + 80)) : Housed room K t :=
  ⟨h.accounts, h.beside, fun y m => (h.sized y m).moved e (same y m)⟩

theorem Housed.low {room : UInt64 → Nat} {K : UInt64 → Prop} {s t : SvmState} (h : Housed room K s) (e : settingOf t = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) : Housed room K t :=
  ⟨h.accounts, h.beside, fun y m => (h.sized y m).low (h.accounts y m) e mem⟩

theorem Housed.data {room : UInt64 → Nat} {K : UInt64 → Prop} {s t : SvmState} {p : UInt64} (h : Housed room K s) (kp : K p)
    (e : settingOf t = settingOf s) (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
        : Housed room K t :=
  ⟨h.accounts, h.beside, fun y m => (h.sized y m).data (h.accounts y m) (h.beside p y kp m).1 e far⟩

theorem Housed.uses {room : UInt64 → Nat} {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (h : Housed room K s) (us : Uses k s t)
    (e : settingOf t = settingOf s) (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Housed room K t :=
  h.low e fun a l => us.mem a (by omega)

/-- **The window of every account of an accepted call ends in the room of the account**, if the accounts that the call is
    given are `Sized`. -/
theorem sized_fits {room : UInt64 → Nat} {K : UInt64 → Prop} {ix infos n seeds k rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (listing : Listing K (callOf s ix infos n seeds k))
    (sized : ∀ y, Account y → K y → Sized room s y) :
    Fits room s.mem (callOf s ix infos n seeds k) (s.cpiHandler s.mem (callOf s ix infos n seeds k)).2 :=
  call_fits h fun info mine _ y place => by
    obtain ⟨-, z, z1, z2, place', kz⟩ := listing info (cpiActiveInfos_mem mine)
    have e : y = z := by
      have := congrArg (· - (72 : UInt64)) (place.symm.trans place')
      simpa only [UInt64.add_sub_cancel] using this
    rw [e]; exact sized z ⟨z1, z2⟩ kz

/-- **Every accepted call that is given accounts of `L` only keeps what the next one needs.** -/
theorem call_housed {room : UInt64 → Nat} {K L : UInt64 → Prop} {ix infos n seeds k rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds k s = .ok rc t) (listing : Listing K (callOf s ix infos n seeds k))
        (sub : ∀ y, K y → L y)
    (housed : Housed room L s) : Housed room L t := by
  have fits := sized_fits h (listing.mono sub) fun y _ => housed.sized y
  refine ⟨housed.accounts, housed.beside, fun y m => call_sized h (housed.accounts y m) (housed.sized y m)
      fun info mine ne w hw a a1 a2 => ?_⟩
  obtain ⟨cell, z, z1, z2, place, kz⟩ := listing info (cpiActiveInfos_mem mine)
  have ay := (housed.accounts y m).1
  refine window_misses (call_pinned h mine) hw cell z1 z2 place (fits info mine _ w hw z (by rw [(window_of hw).2.1.1, place]))
      (by omega) ?_
  obtain ⟨aside, ends⟩ := housed.beside z y (sub z kz) m
  rcases aside with e | c | c
  · exact absurd (by rw [place, e]) ne
  · exact Or.inr (by have := ends (by omega); omega)
  · exact Or.inl (by omega)

/-- The accounts in the first `n` slots of the instruction. -/
def Slots (s : SvmState) (arr : UInt64) (n : Nat) (y : UInt64) : Prop := ∃ i : UInt64, i.toNat < n ∧ y = s.readU64 (arr + 8 * i)

/-- **The premise about the lengths:** each of the `n` accounts listed at `arr` is `Sized`. It speaks of the state `s` only.
    `loaded_sized` shows it of the accounts in a state that the runtime model's loader makes. -/
def Lengths (room : UInt64 → Nat) (s : SvmState) (arr : UInt64) (n : Nat) : Prop :=
  ∀ i : UInt64, i.toNat < n → Sized room s (s.readU64 (arr + 8 * i))

/-- The accounts of an instruction are `Housed`. -/
theorem housed_slots {room : UInt64 → Nat} {s : SvmState} {arr : UInt64} {n : Nat} (inp : Input s arr n)
    (spaced : Spaced room s arr n)
    (lens : Lengths room s arr n) : Housed room (Slots s arr n) s where
  accounts := by rintro _ ⟨i, li, rfl⟩; exact inp.acc i li
  beside := by rintro _ _ ⟨i, li, rfl⟩ ⟨j, lj, rfl⟩; exact spaced i j li lj
  sized := by rintro _ ⟨i, li, rfl⟩; exact lens i li

/-- A recorded length that is the one in the header, with room for 10240 bytes more. -/
theorem sized_entry {room : UInt64 → Nat} {s : SvmState} {y : UInt64} (record : s.callerSlotOrigDataLens y = some (s.readU64
    (y + 80)))
    (fit : (s.readU64 (y + 80)).toNat + 10240 ≤ room y) : Sized room s y := ⟨_, record, by omega, fit⟩

/-- The state records for each of the `n` accounts listed at `arr` the length that stands in its header. -/
def Recorded (s : SvmState) (arr : UInt64) (n : Nat) : Prop :=
  ∀ i : UInt64, i.toNat < n → s.callerSlotOrigDataLens (s.readU64 (arr + 8 * i)) = some (s.readU64 (s.readU64 (arr + 8 * i) + 80))

theorem Recorded.lengths {s : SvmState} {arr : UInt64} {n : Nat} (h : Recorded s arr n) : Lengths (roomOf s) s arr n := fun i li =>
  sized_entry (h i li) (Nat.le_refl _)

/-- **The loader records the lengths.** In the state that the runtime model makes of a transaction (`serializeTx`), every
    account that is given for the first time has its length recorded as it stands in its header, so it is `Sized` with that
    length and 10240 bytes as room. The conditions are upstream's bounds on the size of the input. -/
theorem loaded_sized (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (few : metas.length ≤ 255)
    (small : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (fits : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64)
    {k : Nat} (hk : k < (txAccSpecs c metas signers).length) (first : ((txAccSpecs c metas signers)[k]'hk).isDup = false) :
    let s := serializeTx c metas signers ix progId
    let y := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k
    s.callerSlotOrigDataLens y = some (s.readU64 (y + 80)) ∧ Sized (fun y => (s.readU64 (y + 80)).toNat + 10240) s y := by
  intro s y
  have valid := serializeTx_valid_input c metas signers ix progId few small fits
  have slot := valid.slotsValid k hk
  unfold ValidAccSlot at slot
  rw [first] at slot
  have len : s.readU64 (y + 80) = ((txAccSpecs c metas signers)[k]'hk).dataLen := slot.2.2.2.2.2.2.2.1
  have record : s.callerSlotOrigDataLens y = some (s.readU64 (y + 80)) := by
    rw [len]; exact valid.origDataLensOfSpecs_accPtr hk first
  exact ⟨record, sized_entry record (Nat.le_refl _)⟩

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
      ∀ room : UInt64 → Nat, Fits room near.mem (callOf near 0x200000100 0x200000400 1 0 0)
          (near.cpiHandler near.mem (callOf near 0x200000100 0x200000400 1 0 0)).2 →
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
      have long := fits info member _ w hw _ q.1
      rw [q.2] at long
      have ends := beside.2 (by decide)
      have a : (0x400000008 : UInt64).toNat = 0x400000008 := rfl
      have b : (0x400002860 : UInt64).toNat = 0x400002860 := rfl
      have c : (10256 : UInt64).toNat = 10256 := rfl
      omega
    · cases q

/-! ### Why the lengths have to be recorded -/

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
    recorded length a linked program may still leave the length 20497 in the header of another owner's account, so the next
    call need not fit that room. With the record of 10256 bytes at the start it is refused. That is why `Sized` asks for a
    record. -/
theorem window_is_not_length :
    (∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne none (lengths 20497)) = .ok 0 t ∧
      t.readU64 0x400000058 = 20497) ∧
    ∃ t, sysInvokeSignedC 0x200000100 0x200000400 1 0 0 (foreign linkedOne (some 10256) (lengths 20497)) = .err 1 t :=
  ⟨left_long (by decide +kernel), refused (by decide +kernel)⟩

/-! ### The marks of a lot and of an epoch record -/

/-- `v` is the mark of a lot or of an epoch record, the first word of the two records of the Wrapper that a pool's locked shares
    rest on (`lotMagic` and `epochEndMagic`). -/
def LockMark (v : UInt64) : Prop := v = 0x313030544f4c5550 ∨ v = 0x3130444e454c5550

instance (v : UInt64) : Decidable (LockMark v) := by unfold LockMark; infer_instance

/-- The account at `x` is no lot and no epoch record of the program `W`: if `W` owns it and it has a first word, that word is
    none of the two marks. -/
def Plain (W : Pubkey) (s : SvmState) (x : UInt64) : Prop :=
  readPubkey s (x + 40) = W → 8 ≤ (s.readU64 (x + 80)).toNat → ¬ LockMark (s.readU64 (x + 88))

/-- The accounts of `K` have in `t` the keys that they have in `s`. -/
def Names (K : UInt64 → Prop) (s t : SvmState) : Prop := ∀ y, K y → readPubkey t (y + 8) = readPubkey s (y + 8)

theorem Names.trans {K : UInt64 → Prop} {s t u : SvmState} (a : Names K s t) (b : Names K t u) : Names K s u :=
  fun y m => (b y m).trans (a y m)

/-- The keys of accounts, where the bytes of these keys are as they were. -/
theorem names_of_bytes {K : UInt64 → Prop} {s t : SvmState} (acc : ∀ y, K y → Account y)
    (same : ∀ y, K y → ∀ a : UInt64, y.toNat + 8 ≤ a.toNat → a.toNat < y.toNat + 40 → t.mem a = s.mem a) : Names K s t :=
  fun y m => by
    have big := (acc y m).2
    have e8 : (y + 8).toNat = y.toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun a l r => same y m a (by omega) (by omega)

/-- What a stretch of the program needs of the calls that it makes: no accepted call makes the account at `x` a lot or an epoch
    record of `W`. It speaks of every call, whatever program it goes to, by the called programs of `s`, that is given accounts of
    `K` only while these are `Housed` and have the keys that they have in `s`. It is not assumed of the programs: `Fair` is, and
    speaks of the programs that the Wrapper calls (`LpTargets.harmless_of_fair`). -/
def Harmless (W : Pubkey) (K : UInt64 → Prop) (s : SvmState) (x : UInt64) : Prop :=
  ∀ (u t : SvmState) (ix infos n seeds q rc : UInt64), settingOf u = settingOf s → Names K s u → (∃ room, Housed room K u) →
    Listing K (callOf u ix infos n seeds q) → sysInvokeSignedC ix infos n seeds q u = .ok rc t → Plain W u x → Plain W t x

section
variable {W : Pubkey} {room : UInt64 → Nat} {K : UInt64 → Prop} {s t : SvmState} {x : UInt64}

theorem Harmless.of (h : Harmless W K s x) (e : settingOf t = settingOf s) (n : Names K s t) : Harmless W K t x :=
  fun u v ix infos k seeds q rc a m => h u v ix infos k seeds q rc (a.trans e) (n.trans m)

/-- Steps that keep owner, length and first word. -/
theorem Plain.words (h : Plain W s x) (owner : readPubkey t (x + 40) = readPubkey s (x + 40))
    (size : t.readU64 (x + 80) = s.readU64 (x + 80)) (first : t.readU64 (x + 88) = s.readU64 (x + 88)) : Plain W t x := by
  unfold Plain
  rw [owner, size, first]
  exact h

/-- Steps that keep the bytes `Inside` the account. -/
theorem Plain.same (h : Plain W s x) (ax : Account x) (same : ∀ a : UInt64, Inside x a → t.mem a = s.mem a) : Plain W t x := by
  have big := ax.2
  have e40 : (x + 40).toNat = x.toNat + 40 := plus (by simp; omega)
  have e80 : (x + 80).toNat = x.toNat + 80 := plus (by simp; omega)
  have e88 : (x + 88).toNat = x.toNat + 88 := plus (by simp; omega)
  exact h.words (key_same (by omega) fun a l r => same a ⟨by omega, by omega, by omega⟩)
    (read64_same (by omega) fun a l r => same a ⟨by omega, by omega, by omega⟩)
    (read64_same (by omega) fun a l r => same a ⟨by omega, by omega, by omega⟩)

/-- Steps that write below the accounts only. -/
theorem Plain.low (h : Plain W s x) (ax : Account x) (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a) :
    Plain W t x := h.same ax fun a r => mem a (by have := ax.1; have := r.1; omega)

/-- A length of eight zero bytes. -/
theorem zero_size (a : Account x) (h : ∀ y : UInt64, x.toNat + 80 ≤ y.toNat ∧ y.toNat < x.toNat + 88 → s.mem y = 0) :
    s.readU64 (x + 80) = 0 := by
  have big := a.2
  have e (k : UInt64) (q : k.toNat < 88) : (x + k).toNat = x.toNat + k.toNat := plus (by omega)
  have z (k : UInt64) (q : 80 ≤ k.toNat ∧ k.toNat < 88) : s.mem (x + k) = 0 := h _ (by rw [e k q.2]; omega)
  have z0 := z 80 (by decide); have z1 := z 81 (by decide); have z2 := z 82 (by decide); have z3 := z 83 (by decide)
  have z4 := z 84 (by decide); have z5 := z 85 (by decide); have z6 := z 86 (by decide); have z7 := z 87 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, UInt64.add_assoc]
  simp only [show (80 : UInt64) + 4 = 84 from rfl, show (80 : UInt64) + 1 = 81 from rfl, show (80 : UInt64) + 2 = 82 from rfl,
    show (80 : UInt64) + 3 = 83 from rfl, show (80 : UInt64) + (4 + 1) = 85 from rfl,
    show (80 : UInt64) + (4 + 2) = 86 from rfl, show (80 : UInt64) + (4 + 3) = 87 from rfl, z0, z1, z2, z3, z4, z5, z6, z7]
  rfl

/-- A closed account has no data, so it is no lot and no epoch record. -/
theorem Plain.closed (a : Account x) (h : ∀ y : UInt64, x.toNat + 80 ≤ y.toNat ∧ y.toNat < x.toNat + 88 → s.mem y = 0) :
    Plain W s x := fun _ l => by
  rw [zero_size a h] at l
  exact absurd l (by decide)

/-- An account whose first word is none of the two marks. -/
theorem Plain.first (h : ¬ LockMark (s.readU64 (x + 88))) : Plain W s x := fun _ _ => h

/-- Writes of the program itself into the data of the account at `p`, which leave there the first word as it was or put another
    one that is no mark. -/
theorem Plain.data {p : UInt64} (h : Plain W s x) (ax : Account x) (aside : Aside p x)
    (far : ∀ a : UInt64, a.toNat < p.toNat + 88 ∨ p.toNat + 10328 ≤ a.toNat → t.mem a = s.mem a)
    (mark : t.readU64 (p + 88) = s.readU64 (p + 88) ∨ ¬ LockMark (t.readU64 (p + 88))) : Plain W t x := by
  have big := ax.2
  rcases aside with rfl | c | c
  · rcases mark with e | n
    · have e40 : (p + 40).toNat = p.toNat + 40 := plus (by simp; omega)
      have e80 : (p + 80).toNat = p.toNat + 80 := plus (by simp; omega)
      exact h.words (key_same (by omega) fun a l r => far a (.inl (by omega)))
        (read64_same (by omega) fun a l r => far a (.inl (by omega))) e
    · exact .first n
  · exact h.same ax fun a r => far a (.inr (by have := r.1; omega))
  · exact h.same ax fun a r => far a (.inl (by have := r.2.1; omega))

/-- One call, made after steps that wrote to new stack only. -/
theorem Harmless.call {L : UInt64 → Prop} {u : SvmState} {ix infos n seeds q rc : UInt64} (h : Harmless W L s x)
    (rule : Housed room L s) (ax : Account x) (same : settingOf u = settingOf s)
    (mem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = s.mem a)
    (run : sysInvokeSignedC ix infos n seeds q u = .ok rc t) (listing : Listing K (callOf u ix infos n seeds q))
    (sub : ∀ y, K y → L y) (p : Plain W s x) : Plain W t x :=
  h u t ix infos n seeds q rc same (names_of_bytes rule.accounts fun y m a l _ => mem a (by have := (rule.accounts y m).1; omega))
    ⟨room, rule.low same mem⟩ (listing.mono sub) run (p.low ax mem)
end

/-! ### What a stretch of the program leaves as it was -/

/-- From `s` to `t`, with calls that are given accounts of `K` only: the stack in use keeps its bytes, at most `k` more
    bytes of stack are taken, and the called programs and the recorded lengths are the same. Accounts that are `Housed`, those
    of `K` among them, are so afterwards. If those of `K` are, then every account beside all of them keeps the bytes `Inside`
    it, and every account that is one of `K` or beside them keeps its key. No account becomes a lot or an epoch record, if no
    call makes it one (`Harmless`). -/
structure Frame (K : UInt64 → Prop) (k : Nat) (s t : SvmState) : Prop where
  stack : ∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → t.mem a = s.mem a
  low : t.stackSp.toNat ≤ s.stackSp.toNat
  room : s.stackSp.toNat ≤ t.stackSp.toNat + k
  setting : settingOf t = settingOf s
  housed : ∀ {room : UInt64 → Nat} {L : UInt64 → Prop}, (∀ y, K y → L y) → Housed room L s → Housed room L t
  keeps : ∀ {room : UInt64 → Nat} (x : UInt64), Account x → (∀ y, K y → y ≠ x ∧ Beside room y x) → Housed room K s →
    ∀ a : UInt64, Inside x a → t.mem a = s.mem a
  keys : ∀ {room : UInt64 → Nat} (x : UInt64), Account x → (∀ y, K y → Beside room y x) → Housed room K s →
    ∀ a : UInt64, x.toNat + 8 ≤ a.toNat → a.toNat < x.toNat + 40 → t.mem a = s.mem a
  plain : ∀ {W : Pubkey} {room : UInt64 → Nat} {L : UInt64 → Prop} {x : UInt64}, (∀ y, K y → L y) → Housed room L s → L x →
    Harmless W L s x → Plain W s x → Plain W t x

theorem Frame.refl (K : UInt64 → Prop) (s : SvmState) : Frame K 0 s s :=
  ⟨fun _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _, rfl, fun _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ h => h⟩

theorem Frame.names {K L : UInt64 → Prop} {k : Nat} {room : UInt64 → Nat} {s t : SvmState} (f : Frame K k s t)
    (sub : ∀ y, K y → L y) (r : Housed room L s) : Names L s t :=
  names_of_bytes r.accounts fun x m a l h => f.keys x (r.accounts x m) (fun y n => r.beside y x (sub y n) m) (r.sub sub) a l h

theorem Frame.trans {K : UInt64 → Prop} {j k : Nat} {s t u : SvmState} (a : Frame K j s t) (b : Frame K k t u) : Frame K (j + k) s u :=
  ⟨fun x h l => (b.stack x (Nat.le_trans a.low h) l).trans (a.stack x h l), Nat.le_trans b.low a.low,
    by have := a.room; have := b.room; omega,
    b.setting.trans a.setting, fun sub h => b.housed sub (a.housed sub h),
    fun x ax k r y hy => (b.keeps x ax k (a.housed (fun _ m => m) r) y hy).trans (a.keeps x ax k r y hy),
    fun x ax k r y l h => (b.keys x ax k (a.housed (fun _ m => m) r) y l h).trans (a.keys x ax k r y l h),
    fun sub r m f p => b.plain sub (a.housed sub r) m (f.of a.setting (a.names sub r)) (a.plain sub r m f p)⟩

theorem Frame.more {K : UInt64 → Prop} {j k : Nat} {s t : SvmState} (a : Frame K j s t) (h : j ≤ k) : Frame K k s t :=
  ⟨a.stack, a.low, Nat.le_trans a.room (by omega), a.setting, a.housed, a.keeps, a.keys, a.plain⟩

theorem Frame.mono {K L : UInt64 → Prop} {k : Nat} {s t : SvmState} (a : Frame K k s t) (h : ∀ y, K y → L y) : Frame L k s t :=
  ⟨a.stack, a.low, a.room, a.setting, fun sub => a.housed fun y m => sub y (h y m),
    fun x ax n r => a.keeps x ax (fun y m => n y (h y m)) (r.sub h),
    fun x ax n r => a.keys x ax (fun y m => n y (h y m)) (r.sub h), fun sub => a.plain fun y m => sub y (h y m)⟩

/-- Steps that write to new stack only and call nobody. -/
theorem Frame.of_uses {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (u : Uses k s t) (e : settingOf t = settingOf s)
    (top : s.stackSp.toNat < ACC_MEM_LO.toNat) : Frame K k s t :=
  ⟨fun a h _ => u.mem a h, u.low, u.room, e, fun _ h => h.uses u e top,
    fun x ax _ _ a ha => u.mem a (by have := ax.1; have := ha.1; omega),
    fun x ax _ _ a l _ => u.mem a (by have := ax.1; omega),
    fun _ r m _ p => p.low (r.accounts _ m) fun a l => u.mem a (by omega)⟩

/-- A word on the stack that was in use. -/
theorem Frame.word {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (f : Frame K k s t) {p : UInt64} (h : s.stackSp.toNat ≤ p.toNat)
    (l : p.toNat + 8 ≤ ACC_MEM_LO.toNat) : t.readU64 p = s.readU64 p := by
  have : ACC_MEM_LO.toNat = 0x400000000 := rfl
  exact read64_same (by omega) (fun x a b => f.stack x (Nat.le_trans h a) (by omega))

/-- The key of an account that the calls were given, or that lies beside all of them. -/
theorem Frame.key {K : UInt64 → Prop} {k : Nat} {s t : SvmState} {room : UInt64 → Nat} (f : Frame K k s t) {x : UInt64} (ax : Account x)
    (beside : ∀ y, K y → Beside room y x) (rule : Housed room K s) : readPubkey t (x + 8) = readPubkey s (x + 8) := by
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
    (same : settingOf u = settingOf s)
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
  have handled : settingOf t = settingOf s := (call_setting call).trans same
  have given : ∀ y, y ∈ l.map Prod.fst → K y := fun y m => by
    obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
    exact (high p m1).1
  refine ⟨fun x h k => (call_keeps call k fun info m => ?_).trans (use.mem x h), ?_, ?_, handled,
    fun sub rule => call_housed call listing (fun y m => sub y (given y m)) (rule.uses use same top), fun x ax apart rule a ha =>
        ?_,
    fun x ax beside rule a l h => ?_,
    fun sub rule m f p => f.call rule (rule.accounts _ m) same (fun a l => use.mem a (by omega)) call listing
      (fun y k => sub y (given y k)) p⟩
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
  · refine (call_outside call (sized_fits call (listing.mono given) fun y _ => (rule.uses use same top).sized y)
        (by have := ax.1; have := ha.1; omega) listing fun y _ m _ => ?_).trans
      (use.mem a (by have := ax.1; have := ha.1; omega))
    obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m
    obtain ⟨ne, aside, ends⟩ := apart _ (high p m1).1
    have h1 := ha.1; have h2 := ha.2.1
    rcases aside with rfl | c | c
    · exact absurd rfl ne
    · exact Or.inr (Nat.le_trans (ends (by omega)) h1)
    · exact Or.inl (by omega)
  · refine (call_outside call (sized_fits call (listing.mono given) fun y _ => (rule.uses use same top).sized y)
        (by have := ax.1; omega) listing fun y _ m _ => ?_).trans (use.mem a (by have := ax.1; omega))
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
    (same : settingOf u = settingOf s)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (ax : Account x) (high : ∀ a ∈ l, Beside room a.1 x ∧ Account a.1)
    (rule : Housed room (fun y => y ∈ l.map Prod.fst) s)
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
  refine (call_outside call (sized_fits call listing fun y _ => (rule.uses use same top).sized y)
      (by have := ax.1; have := ha.1; omega) listing fun y _ m named => ?_).trans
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
  ∀ (room : UInt64 → Nat) (x : UInt64), Account x → (∀ y, K y → Beside room y x) → Housed room K s →
    (∀ y, W y → readPubkey s (x + 8) ≠ readPubkey s (y + 8)) → Same x s t

/-- The same call as `send_frame`, for all accounts that the block does not name as writable. -/
theorem send_spares {K W : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q P d len : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : settingOf u = settingOf s)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (high : ∀ a ∈ l, K a.1 ∧ Account a.1) (writes : ∀ a ∈ l, a.2.1 ≠ 0 → W a.1) :
    Spared K W s t := fun _ _ ax beside rule others =>
  send_reads us e top f w same hn c run head ax (fun a m => ⟨beside _ (high a m).1, (high a m).2⟩)
    (rule.sub fun y m => by obtain ⟨p, m1, rfl⟩ := List.mem_map.mp m; exact (high p m1).1)
    fun a m z => others _ (writes a m z)

/-- **`Frame` and `Spared` in one:** the calls from `s` to `t` are given accounts of `K` only and may write those of `W` only. -/
structure Guard (K W : UInt64 → Prop) (k : Nat) (s t : SvmState) : Prop where
  frame : Frame K k s t
  spares : Spared K W s t
  sub : ∀ y, W y → K y

/-- Where every account that the calls are given is one they may write. -/
theorem Guard.all {K : UInt64 → Prop} {k : Nat} {s t : SvmState} (f : Frame K k s t) : Guard K K k s t :=
  ⟨f, fun _ x ax beside rule others => f.keeps x ax (fun y m => ⟨fun e => others y m (by rw [e]), beside y m⟩) rule, fun _ m => m⟩

theorem Guard.mono {K L W V : UInt64 → Prop} {k : Nat} {s t : SvmState} (a : Guard K W k s t) (h : ∀ y, K y → L y)
    (h' : ∀ y, W y → V y) (sub : ∀ y, V y → L y) : Guard L V k s t :=
  ⟨a.frame.mono h, fun room x ax beside rule others => a.spares room x ax (fun y m => beside y (h y m)) (rule.sub h) fun y m =>
    others y (h' y m), sub⟩

theorem Guard.more {K W : UInt64 → Prop} {j k : Nat} {s t : SvmState} (a : Guard K W j s t) (h : j ≤ k) : Guard K W k s t :=
  ⟨a.frame.more h, a.spares, a.sub⟩

theorem Guard.trans {K W : UInt64 → Prop} {j k : Nat} {s t u : SvmState} (a : Guard K W j s t) (b : Guard K W k t u) :
    Guard K W (j + k) s u := by
  refine ⟨a.frame.trans b.frame, fun room x ax beside rule others => ?_, a.sub⟩
  have key (y : UInt64) (m : W y) := a.frame.key (rule.accounts y (a.sub y m)) (fun z n => rule.beside z y n (a.sub y m)) rule
  exact (a.spares room x ax beside rule others).trans (b.spares room x ax beside (a.frame.housed (fun _ m => m) rule) fun y m => by
    rw [a.frame.key ax beside rule, key y m]; exact others y m)

/-- One call that goes out of a block on the stack, by the accounts laid into the block: `send_frame` and `send_spares`. -/
theorem send_guard {K W : UInt64 → Prop} {s s0 s1 u t : SvmState} {b i cnt seeds q P d len : UInt64} {n size : Nat} {l : List Seat}
    {v : Unit} (us : Uses size s s0) (e : b.toNat + size = s.stackSp.toNat) (top : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (f : Filled s0 s1 b i n l)
    (w : Touched (fun x => b.toNat ≤ x ∧ x < b.toNat + 40 ∨ b.toNat + n ≤ x ∧ x < b.toNat + size) s1 u)
    (same : settingOf u = settingOf s)
    (hn : cnt.toNat = l.length) (c : 40 + 16 * l.length ≤ i.toNat ∧ i.toNat + 56 * l.length ≤ n ∧ n ≤ size)
    (run : (sysInvokeSignedC b (b + i) cnt seeds q >>= fun rc => SolanaM.require (rc == 0) rc) u = .ok v t)
    (head : Head u b P (b + 40) cnt d len) (sub : ∀ y, W y → K y)
    (high : ∀ a ∈ l, (K a.1 ∧ (a.2.1 ≠ 0 → W a.1)) ∧ Account a.1) : Guard K W size s t :=
  ⟨send_frame us e top f w same hn c run fun a m => ⟨(high a m).1.1, (high a m).2⟩,
    send_spares us e top f w same hn c run head (fun a m => ⟨(high a m).1.1, (high a m).2⟩) fun a m => (high a m).1.2, sub⟩

/-- Writes behind the first 40 bytes of a block leave the head of the call. -/
theorem head_behind {s t : SvmState} {b P m n d len : UInt64} {a k : Nat} (h : Head s b P m n d len) (w : Wrote a k s t)
    (l : b.toNat + 40 ≤ a) (z : b.toNat + 40 < 2 ^ 64) : Head t b P m n d len := h.keep w.touched z (fun x h => by omega)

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
    programs and the recorded lengths are still the same. -/
macro "nx " x:ident u:ident e:ident " at " h:ident hh:ident : tactic =>
  `(tactic| (have next := bind_ok.mp $h; clear $h; obtain ⟨$x:ident, $u:ident, $e:ident, $h:ident⟩ := next; replace $hh :=
      (setting_ok $e).trans $hh))

end PerpUpG0004.CallFrame
