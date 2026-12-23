/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  That a destination is none of the accounts a called program is told to write, from the program's own refusal of a
  repeated account, and what that gives: a called program leaves the destination's token owner as it is, if it writes
  only the accounts it is given as writable.
-/
import PerpUpG0003.Orders
import PerpUpG0003.LpExits

set_option autoImplicit false

namespace PerpUpG0003.LpDistinct

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.Wrapper PerpUpG0003.LpExits

/-! ### A called program writes only what it is given as writable -/

/-- Every account the call names as writable is one of the `n` accounts of the transaction listed at `arr`. -/
def Listed (s : SvmState) (arr : UInt64) (n : Nat) (m : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ meta' ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, meta'.isWritable = true →
    ∃ j : UInt64, j.toNat < n ∧ meta'.pubkeyPtr = s.readU64 (arr + 8 * j) + 8

/-- Every account info of the call stands for one of the `n` accounts of the transaction listed at `arr`. -/
def Mapped (s : SvmState) (arr : UInt64) (n : Nat) (inv : CpiInvocation) : Prop :=
  ∀ info ∈ inv.infos, ∃ j : UInt64, j.toNat < n ∧ info.lamportsPtr = s.readU64 (arr + 8 * j) + 72

/-- ASSUMED RUNTIME RULE, about the account at `x`, whose key stands at `x + 8` in `s`: **a called program changes no byte
    of its token owner unless the call names that key as writable.** It is asked only of calls with a valid account
    mapping: the call passes the runtime's checks of signer seeds, privileges (so a writable account was writable for the
    caller) and places of the account infos it uses (`cpiPrivilegesValid`, `cpiAccountInfosValid`), every account info
    stands for one of the transaction's accounts (`Mapped`), every account named as writable is one of them (`Listed`),
    and its key reads in the memory of the call as the transaction gave it (`NamesInput`). Of any other call nothing is
    assumed. It is a hypothesis of the theorems that use it, never an axiom. -/
def WritesDeclared (s : SvmState) (arr : UInt64) (n : Nat) (x : UInt64) : Prop :=
  ∀ (m : UInt64 → UInt8) (inv : CpiInvocation), cpiPrivilegesValid m inv = true → cpiAccountInfosValid m inv = true →
    Mapped s arr n inv → Listed s arr n m inv → NamesInput s m inv →
    (∀ meta' ∈ decodeCpiMetas m inv.metasPtr inv.metasLen.toNat, meta'.isWritable = true →
      readPubkey s meta'.pubkeyPtr ≠ readPubkey s (x + 8)) →
    ∀ a : UInt64, x.toNat + 120 ≤ a.toNat → a.toNat < x.toNat + 152 → (s.cpiHandler m inv).2 a = m a

/-- The rule can be met: it holds of called programs that succeed and change nothing. -/
theorem writesDeclared_of_idle (s : SvmState) (arr : UInt64) (n : Nat) (x : UInt64) (idle : s.cpiHandler = fun m _ => (0, m)) :
    WritesDeclared s arr n x :=
  fun _ _ _ _ _ _ _ _ _ _ _ => by rw [idle]

/-- An order whose accounts are all accounts of the transaction, the writable ones with keys other than that of `x`, keeps
    the token owner of `x`, in calls that name their writable accounts by the keys of `s`. -/
theorem keeps_order {s : SvmState} {arr : UInt64} {n : Nat} {o : Order} {x : UInt64} (w : WritesDeclared s arr n x)
    (listed : ∀ a ∈ o.accounts, ∃ j : UInt64, j.toNat < n ∧ a.1 = s.readU64 (arr + 8 * j))
    (other : ∀ a ∈ o.accounts, a.2.1 ≠ 0 → readPubkey s (a.1 + 8) ≠ readPubkey s (x + 8)) :
    KeepsOwner s (OnInput s (Placed o)) x := by
  intro u t ix infos k seeds q rc handler placed run a low high
  obtain ⟨⟨-, len, metas, -, -, sent⟩, names⟩ := placed
  refine call_same run ?_
  rw [handler]
  have seat (meta' : CpiAccountMeta) (member : meta' ∈ decodeCpiMetas u.mem (callOf u ix infos k seeds q).metasPtr
      (callOf u ix infos k seeds q).metasLen.toNat) (writable : meta'.isWritable = true) :
      ∃ a ∈ o.accounts, meta' = seen a ∧ a.2.1 ≠ 0 := by
    rw [len, metas] at member
    obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
    exact ⟨b, inside, rfl, by simpa [seen] using writable⟩
  refine w _ _ (call_valid run).1 (call_valid run).2 (fun info member => ?_) (fun meta' member writable => ?_) names
    (fun meta' member writable => ?_) a low high
  · obtain ⟨b, inside, e⟩ := sent info member
    obtain ⟨c, inner, rfl⟩ := List.mem_map.mp inside
    obtain ⟨j, l, h⟩ := listed c inner
    exact ⟨j, l, by rw [e, h]⟩
  · obtain ⟨b, inside, rfl, -⟩ := seat meta' member writable
    obtain ⟨j, l, e⟩ := listed b inside
    exact ⟨j, l, by simp only [seen, e]⟩
  · obtain ⟨b, inside, rfl, nz⟩ := seat meta' member writable
    exact other b inside nz

/-- The same for a transfer: its source and destination are the accounts it is given as writable. -/
theorem keeps_transfer {s : SvmState} {arr : UInt64} {n : Nat} {c : Transfer} {x : UInt64} (w : WritesDeclared s arr n x)
    (source : ∃ j : UInt64, j.toNat < n ∧ c.source = s.readU64 (arr + 8 * j))
    (mint : ∃ j : UInt64, j.toNat < n ∧ c.mint = s.readU64 (arr + 8 * j))
    (dest : ∃ j : UInt64, j.toNat < n ∧ c.dest = s.readU64 (arr + 8 * j))
    (signer : ∃ j : UInt64, j.toNat < n ∧ c.signer = s.readU64 (arr + 8 * j))
    (source' : readPubkey s (c.source + 8) ≠ readPubkey s (x + 8)) (dest' : readPubkey s (c.dest + 8) ≠ readPubkey s (x + 8)) :
    KeepsOwner s (OnInput s (Asks c)) x := by
  intro u t ix infos k seeds q rc handler asks run a low high
  obtain ⟨⟨-, len, -, metas, -, -, -, sent⟩, names⟩ := asks
  refine call_same run ?_
  rw [handler]
  have seat (meta' : CpiAccountMeta) (member : meta' ∈ decodeCpiMetas u.mem (callOf u ix infos k seeds q).metasPtr
      (callOf u ix infos k seeds q).metasLen.toNat) (writable : meta'.isWritable = true) :
      meta'.pubkeyPtr = c.source + 8 ∨ meta'.pubkeyPtr = c.dest + 8 := by
    rw [len, show (4 : UInt64).toNat = 4 from rfl, metas] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · cases writable
    · exact .inr rfl
    · cases writable
  refine w _ _ (call_valid run).1 (call_valid run).2 (fun info member => ?_) (fun meta' member writable => ?_) names
    (fun meta' member writable => ?_) a low high
  · obtain ⟨b, inside, e⟩ := sent info member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · obtain ⟨j, l, h⟩ := source; exact ⟨j, l, by rw [e, h]⟩
    · obtain ⟨j, l, h⟩ := mint; exact ⟨j, l, by rw [e, h]⟩
    · obtain ⟨j, l, h⟩ := dest; exact ⟨j, l, by rw [e, h]⟩
    · obtain ⟨j, l, h⟩ := signer; exact ⟨j, l, by rw [e, h]⟩
  · rcases seat meta' member writable with e | e
    · obtain ⟨j, l, h⟩ := source; exact ⟨j, l, by rw [e, h]⟩
    · obtain ⟨j, l, h⟩ := dest; exact ⟨j, l, by rw [e, h]⟩
  · rcases seat meta' member writable with e | e
    · rw [e]; exact source'
    · rw [e]; exact dest'

/-! ### The entrypoint's account list -/

/-- Where the walk over the serialized input stands for account `k`, when it starts at `a0`. -/
def walk (s : SvmState) (a0 : UInt64) : Nat → UInt64
  | 0 => a0
  | k + 1 =>
    if s.mem (walk s a0 k) = 0xff then walk s a0 k + ((s.readU64 (walk s a0 k + 80) + 10343) &&& 0xfffffffffffffff8)
    else walk s a0 k + 8

/-- The walk over `n` accounts stays where the runtime puts accounts and goes upwards. -/
structure Upward (s : SvmState) (a0 : UInt64) (n : Nat) : Prop where
  placed : ∀ k < n, Account (walk s a0 k)
  rises : ∀ j k, j < k → k < n → (walk s a0 j).toNat < (walk s a0 k).toNat

theorem Upward.injective {s : SvmState} {a0 : UInt64} {n j k : Nat} (u : Upward s a0 n) (lj : j < n) (lk : k < n)
    (e : walk s a0 j = walk s a0 k) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := u.rises j k h lk; rw [e] at this; omega
  · exact h
  · have := u.rises k j h lj; rw [e] at this; omega

/-- A word of the input, unchanged while only the stack below it is written. -/
theorem input_word {s u : SvmState} (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) {c : UInt64}
    (a : Account c) : u.readU64 (c + 80) = s.readU64 (c + 80) := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have := a.1; have := a.2
  have e : (c + 80).toNat = c.toNat + 80 := plus (by simp; omega)
  exact read64_same (by omega) fun x x1 _ => same x (by omega)

/-- The cursor after account `k`, read in a state whose input is that of `s`. -/
theorem cursor_next {s u v : SvmState} {a0 next : UInt64} {n k : Nat} (up : Upward s a0 n) (lk : k < n)
    (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x)
    (h : AccountView.nextCursor (walk s a0 k) u = .ok next v) : next = walk s a0 (k + 1) ∧ v = u := by
  rw [AccountView.nextCursor_exact] at h
  cases h
  have a := up.placed k lk
  refine ⟨?_, rfl⟩
  rw [same _ a.1, show ABI.accDataLenOffset = 80 from rfl, input_word same a]
  rfl

/-- The place of slot `i` in the list, and that writing it leaves the input alone. -/
theorem slot_at {arr i count : UInt64} (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (h : i.toNat < count.toNat) :
    (arr + 8 * i).toNat = arr.toNat + 8 * i.toNat := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  rw [plus (by omega), e]

/-- What writing one slot does: the slot holds the value, the other slots and the input are as before. -/
theorem slot_write {u : SvmState} {arr i count v : UInt64} (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat)
    (h : i.toNat < count.toNat) :
    (u.writeU64 (arr + 8 * i) v).readU64 (arr + 8 * i) = v ∧
      (∀ j : UInt64, j.toNat < count.toNat → j ≠ i → (u.writeU64 (arr + 8 * i) v).readU64 (arr + 8 * j) = u.readU64 (arr + 8 * j)) ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (u.writeU64 (arr + 8 * i) v).mem x = u.mem x := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have e := slot_at fit h
  have w := wrote64 u (p := arr + 8 * i) (v := v) (by omega)
  refine ⟨SvmState.readU64_writeU64_same .., fun j lj ne => ?_, fun x l => w.mem x (by omega)⟩
  have ej := slot_at fit lj
  have : j.toNat ≠ i.toNat := fun q => ne (UInt64.toNat_inj.mp q)
  exact w.r64 (by omega) (by omega)

/-- The assumption about the walk can be met: it holds where every marker on the way says "repeated". -/
theorem upward_of_repeats (s : SvmState) (a0 : UInt64) (n : Nat) (zero : ∀ x, s.mem x = 0) (start : a0 = ACC_MEM_LO)
    (few : n ≤ 1000) : Upward s a0 n := by
  subst start
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have at' : ∀ k ≤ 1000, (walk s ACC_MEM_LO k).toNat = 0x400000000 + 8 * k := by
    intro k
    induction k with
    | zero => intro _; exact lo
    | succ k ih =>
      intro l
      have e := ih (by omega)
      have no : ¬ s.mem (walk s ACC_MEM_LO k) = 0xff := by rw [zero]; decide
      rw [walk, ite_eq_right no, plus (by simp; omega), e]
      simp; omega
  refine ⟨fun k l => ?_, fun j k jk l => ?_⟩
  · have := at' k (by omega); exact ⟨by omega, by omega⟩
  · rw [at' j (by omega), at' k (by omega)]; omega

/-! ### A list without repeats -/

/-- The list after a successful collection: slot `k` holds where the walk stands for account `k`. -/
theorem loop_listed {s : SvmState} {a0 arr count : UInt64} (up : Upward s a0 count.toNat)
    (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) :
    ∀ (rest : Nat) (i : UInt64) (u t : SvmState) (done : Unit), count.toNat - i.toNat = rest → 0 < i.toNat →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) →
      (∀ k : UInt64, k.toNat < i.toNat → k.toNat < count.toNat → u.readU64 (arr + 8 * k) = walk s a0 k.toNat) →
      collectLoop (walk s a0 (i.toNat - 1)) arr i count u = .ok done t →
      ∀ k : UInt64, k.toNat < count.toNat → t.readU64 (arr + 8 * k) = walk s a0 k.toNat := by
  intro rest
  induction rest with
  | zero =>
    intro i u t done r _ _ filled h k lk
    rw [collectLoop] at h
    have no : ¬ i < count := fun q => by have := UInt64.lt_iff_toNat_lt.mp q; omega
    rw [dite_eq_right no] at h
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact filled k (by omega) lk
  | succ rest ih =>
    intro i u t done r pos same filled h k lk
    have l : i.toNat < count.toNat := by omega
    rw [collectLoop, dite_eq_left (UInt64.lt_iff_toNat_lt.mpr l)] at h
    obtain ⟨next, u1, n1, h1⟩ := bind_ok.mp h
    obtain ⟨e1, e2⟩ := cursor_next up (by omega) same n1
    rw [show i.toNat - 1 + 1 = i.toNat by omega] at e1
    subst e1 e2
    obtain ⟨marker, u2, m1, h2⟩ := bind_ok.mp h1
    have m2 : u2 = u1 := by
      cases m1; rfl
    subst u2
    obtain ⟨_, u3, q, h3⟩ := bind_ok.mp h2
    obtain ⟨-, rfl⟩ := require_ok.mp q
    obtain ⟨_, u4, st, h4⟩ := bind_ok.mp h3
    obtain rfl := store64_ok.mp st
    obtain ⟨here, others, input⟩ := slot_write (u := u3) (v := walk s a0 i.toNat) fit l
    have lc : count.toNat < 2 ^ 64 := count.toBitVec.isLt
    have i1 : (i + 1).toNat = i.toNat + 1 := plus (by simp; omega)
    refine ih (i + 1) _ t done (by omega) (by omega) (fun x y => (input x y).trans (same x y)) (fun j lj lc' => ?_) ?_ k lk
    · by_cases e : j = i
      · subst e; exact here
      · have : j.toNat ≠ i.toNat := fun q => e (UInt64.toNat_inj.mp q)
        exact (others j lc' e).trans (filled j (by omega) lc')
    · rw [show (i + 1).toNat - 1 = i.toNat by omega]; exact h4

/-- **`collect` refuses a repeated account**: after it succeeds, two slots of the list hold the same account only if they
    are the same slot. It assumes that the walk over the input goes upwards (`Upward`) and that the list lies below the
    accounts. -/
theorem collect_distinct {s t : SvmState} {a0 arr count : UInt64} {done : Unit} (up : Upward s a0 count.toNat)
    (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (some' : 0 < count.toNat) (h : collect a0 arr count s = .ok done t)
    (i j : UInt64) (li : i.toNat < count.toNat) (lj : j.toNat < count.toNat)
    (same : t.readU64 (arr + 8 * i) = t.readU64 (arr + 8 * j)) : i = j := by
  unfold collect at h
  obtain ⟨_, u, st, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp st
  have z : arr + 0 = arr + 8 * 0 := rfl
  rw [z] at h
  obtain ⟨here, -, input⟩ := slot_write (u := s) (i := 0) (v := a0) fit (by simpa using some')
  have filled := loop_listed up fit (count.toNat - 1) 1 _ t done (by simp) (by decide) input
    (fun k lk _ => by
      have : k = 0 := UInt64.toNat_inj.mp (by simp at lk ⊢; omega)
      subst this; exact here)
    (by rw [show (1 : UInt64).toNat - 1 = 0 from rfl]; exact h)
  rw [filled i li, filled j lj] at same
  exact UInt64.toNat_inj.mp (up.injective li lj same)

/-! ### A list with permitted repeats -/

/-- The repeats that `aliases` permits can name no chain: the earlier position comes before, is itself no permitted
    repeat, and has no other position that may repeat it. -/
structure Sound (aliases : UInt64) : Prop where
  earlier : ∀ i : UInt64, 0 < i.toNat → twin aliases i ≠ 0xff → (twin aliases i).toNat < i.toNat
  first : ∀ i : UInt64, 0 < i.toNat → twin aliases i ≠ 0xff → 0 < (twin aliases i).toNat → twin aliases (twin aliases i) = 0xff
  single : ∀ i j : UInt64, 0 < i.toNat → 0 < j.toNat → twin aliases i ≠ 0xff → twin aliases i = twin aliases j → i = j

theorem twin_small (aliases i : UInt64) (h : twin aliases i ≠ 0xff) : (twin aliases i &&& 0xf) = twin aliases i := by
  have low (x : UInt64) : (x &&& 0xf) &&& 0xf = x &&& 0xf := by rw [UInt64.and_assoc]; rfl
  unfold twin at h ⊢
  split at h
  · rename_i c; rw [ite_eq_left c]; exact low _
  · rename_i c
    split at h
    · rename_i d; rw [ite_eq_right c, ite_eq_left d]; exact low _
    · exact absurd rfl h

/-- Which account of the walk slot `k` holds: its own, or that of the earlier position it may repeat. -/
def Holds' (s : SvmState) (a0 aliases : UInt64) (k : UInt64) (v : UInt64) : Prop :=
  v = walk s a0 k.toNat ∧ (0 < k.toNat → s.mem (walk s a0 k.toNat) = 0xff) ∨
    0 < k.toNat ∧ twin aliases k ≠ 0xff ∧ s.mem (walk s a0 k.toNat) ≠ 0xff ∧ v = walk s a0 (twin aliases k).toNat

theorem paired_listed {s : SvmState} {a0 arr count aliases : UInt64} (up : Upward s a0 count.toNat) (sound : Sound aliases)
    (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) :
    ∀ (rest : Nat) (i : UInt64) (u t : SvmState) (done : Unit), count.toNat - i.toNat = rest → 0 < i.toNat →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) →
      (∀ k : UInt64, k.toNat < i.toNat → k.toNat < count.toNat → Holds' s a0 aliases k (u.readU64 (arr + 8 * k))) →
      collectPairedLoop (walk s a0 (i.toNat - 1)) arr i count aliases u = .ok done t →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
        ∀ k : UInt64, k.toNat < count.toNat → Holds' s a0 aliases k (t.readU64 (arr + 8 * k)) := by
  intro rest
  induction rest with
  | zero =>
    intro i u t done r _ same filled h
    rw [collectPairedLoop] at h
    have no : ¬ i < count := fun q => by have := UInt64.lt_iff_toNat_lt.mp q; omega
    rw [dite_eq_right no] at h
    obtain ⟨-, rfl⟩ := pure_ok.mp h
    exact ⟨same, fun k lk => filled k (by omega) lk⟩
  | succ rest ih =>
    intro i u t done r pos same filled h
    have l : i.toNat < count.toNat := by omega
    have lc : count.toNat < 2 ^ 64 := count.toBitVec.isLt
    have i1 : (i + 1).toNat = i.toNat + 1 := plus (by simp; omega)
    rw [collectPairedLoop, dite_eq_left (UInt64.lt_iff_toNat_lt.mpr l)] at h
    obtain ⟨next, u1, n1, h1⟩ := bind_ok.mp h
    obtain ⟨e1, e2⟩ := cursor_next up (by omega) same n1
    rw [show i.toNat - 1 + 1 = i.toNat by omega] at e1
    subst e1 e2
    obtain ⟨marker, u2, m1, h2⟩ := bind_ok.mp h1
    have m2 : u2 = u1 ∧ marker = s.mem (walk s a0 i.toNat) := by
      cases m1; exact ⟨rfl, same _ (up.placed _ l).1⟩
    obtain ⟨rfl, hm⟩ := m2
    -- whatever the branch stores, the rest of the loop goes on from a list that is filled one slot further
    have go (v : UInt64) (w : SvmState) (stored : w = u2.writeU64 (arr + 8 * i) v) (fits : Holds' s a0 aliases i v)
        (go_on : collectPairedLoop (walk s a0 i.toNat) arr (i + 1) count aliases w = .ok done t) :
        (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
          ∀ k : UInt64, k.toNat < count.toNat → Holds' s a0 aliases k (t.readU64 (arr + 8 * k)) := by
      obtain ⟨here, others, input⟩ := slot_write (u := u2) (v := v) fit l
      subst stored
      refine ih (i + 1) _ t done (by omega) (by omega) (fun x y => (input x y).trans (same x y)) (fun j lj lc' => ?_)
        (by rw [show (i + 1).toNat - 1 = i.toNat by omega]; exact go_on)
      by_cases e : j = i
      · subst e; rw [here]; exact fits
      · have : j.toNat ≠ i.toNat := fun q => e (UInt64.toNat_inj.mp q)
        rw [others j lc' e]; exact filled j (by omega) lc'
    split at h2
    · rename_i fresh
      obtain ⟨_, u3, st, h3⟩ := bind_ok.mp h2
      have full : s.mem (walk s a0 i.toNat) = 0xff := hm.symm.trans (eq_of_beq fresh)
      exact go _ u3 (store64_ok.mp st) (.inl ⟨rfl, fun _ => full⟩) h3
    · rename_i dup
      obtain ⟨_, u3, q, h3⟩ := bind_ok.mp h2
      obtain ⟨named, rfl⟩ := require_ok.mp q
      obtain ⟨v, u4, ld, h4⟩ := bind_ok.mp h3
      obtain ⟨rfl, rfl⟩ := load64_ok.mp ld
      obtain ⟨_, u5, st, h5⟩ := bind_ok.mp h4
      have notFull : s.mem (walk s a0 i.toNat) ≠ 0xff := fun e => dup (beq_iff_eq.mpr (hm.trans e))
      have paired : twin aliases i ≠ 0xff := fun e => by
        have m3 : marker.toUInt64 = 0xff := (eq_of_beq named).trans e
        have : marker = 0xff := by
          have q := congrArg UInt64.toUInt8 m3
          rwa [UInt8.toUInt8_toUInt64] at q
        exact notFull (hm.symm.trans this)
      have before := sound.earlier i pos paired
      have original : u4.readU64 (arr + 8 * twin aliases i) = walk s a0 (twin aliases i).toNat := by
        rcases filled (twin aliases i) before (by omega) with ⟨e, -⟩ | ⟨p, d, m, -⟩
        · exact e
        · exact absurd (sound.first i pos paired p) d
      have value : u4.readU64 (arr + (8 * (twin aliases i &&& 0xf) : UInt64)) = walk s a0 (twin aliases i).toNat := by
        rw [twin_small aliases i paired]; exact original
      exact go _ u5 (store64_ok.mp st) (.inr ⟨pos, paired, notFull, value⟩) h5

/-- **`collectPaired` refuses a repeated account but for the pairs it names**: after it succeeds, two slots of the list
    hold the same account only if they are the same slot, or one is the permitted repeat of the other. It assumes that the
    walk over the input goes upwards (`Upward`) and that the list lies below the accounts. -/
theorem paired_distinct {s t : SvmState} {a0 arr count aliases : UInt64} {done : Unit} (up : Upward s a0 count.toNat)
    (sound : Sound aliases) (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (some' : 0 < count.toNat)
    (h : collectPaired a0 arr count aliases s = .ok done t)
    (i j : UInt64) (li : i.toNat < count.toNat) (lj : j.toNat < count.toNat)
    (same : t.readU64 (arr + 8 * i) = t.readU64 (arr + 8 * j)) :
    i = j ∨ 0 < i.toNat ∧ twin aliases i = j ∨ 0 < j.toNat ∧ twin aliases j = i := by
  unfold collectPaired at h
  obtain ⟨_, u, st, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp st
  have z : arr + 0 = arr + 8 * 0 := rfl
  rw [z] at h
  obtain ⟨here, -, input⟩ := slot_write (u := s) (i := 0) (v := a0) fit (by simpa using some')
  have filled := paired_listed up sound fit (count.toNat - 1) 1 _ t done (by simp) (by decide) input
    (fun k lk _ => by
      have : k = 0 := UInt64.toNat_inj.mp (by simp at lk ⊢; omega)
      subst this; exact .inl ⟨here, fun p => absurd p (by decide)⟩)
    (by rw [show (1 : UInt64).toNat - 1 = 0 from rfl]; exact h)
  replace filled := filled.2
  have eq_of {x y : UInt64} (lx : x.toNat < count.toNat) (ly : y.toNat < count.toNat) (e : walk s a0 x.toNat = walk s a0 y.toNat) :
      x = y := UInt64.toNat_inj.mp (up.injective lx ly e)
  have inside (x : UInt64) (lx : x.toNat < count.toNat) (p : 0 < x.toNat) (d : twin aliases x ≠ 0xff) :
      (twin aliases x).toNat < count.toNat := by
    have := sound.earlier x p d; omega
  rcases filled i li with ⟨ei, -⟩ | ⟨pi, di, -, ei⟩ <;> rcases filled j lj with ⟨ej, -⟩ | ⟨pj, dj, -, ej⟩ <;>
    rw [ei, ej] at same
  · exact .inl (eq_of li lj same)
  · exact .inr (.inr ⟨pj, (eq_of li (inside j lj pj dj) same).symm⟩)
  · exact .inr (.inl ⟨pi, eq_of (inside i li pi di) lj same⟩)
  · exact .inl (sound.single i j pi pj di (eq_of (inside i li pi di) (inside j lj pj dj) same))

/-! ### The pairs of this program -/

theorem twin_of (aliases i : UInt64) (h : twin aliases i ≠ 0xff) :
    aliases &&& 0xff = i ∨ (aliases >>> 16) &&& 0xff = i := by
  unfold twin at h
  split at h
  · rename_i c; exact .inl (eq_of_beq c)
  · split at h
    · rename_i d; exact .inr (eq_of_beq d)
    · exact absurd rfl h

/-- `CollectRequest`: position 7 may repeat 5, and position 8 may repeat 6. -/
theorem sound_collect : Sound collectAliases := by
  have only (i : UInt64) (h : twin collectAliases i ≠ 0xff) : i = 7 ∨ i = 8 := by
    rcases twin_of _ _ h with e | e
    · exact .inl (e.symm.trans (by decide))
    · exact .inr (e.symm.trans (by decide))
  refine ⟨fun i _ h => ?_, fun i _ h _ => ?_, fun i j _ _ h e => ?_⟩
  · rcases only i h with rfl | rfl <;> decide
  · rcases only i h with rfl | rfl <;> decide
  · have hj : twin collectAliases j ≠ 0xff := e ▸ h
    rcases only i h with rfl | rfl <;> rcases only j hj with rfl | rfl
    · rfl
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · rfl

/-- `ExecuteLpRequest`: position 15 may repeat 0. -/
theorem sound_execute : Sound executeAliases := by
  have only (i : UInt64) (p : 0 < i.toNat) (h : twin executeAliases i ≠ 0xff) : i = 15 := by
    rcases twin_of _ _ h with e | e
    · exact e.symm.trans (by decide)
    · have : i = 0 := e.symm.trans (by decide)
      subst this; exact absurd p (by decide)
  refine ⟨fun i p h => ?_, fun i p h q => ?_, fun i j p q h e => ?_⟩
  · rw [only i p h]; decide
  · rw [only i p h] at q; exact absurd q (by decide)
  · rw [only i p h, only j q (e ▸ h)]

/-! ### The keys of the collected accounts -/

/-- ASSUMED RUNTIME RULE: **two entries of the input that are not marked as repeats have different keys.** The first entry
    carries no mark that the program reads. It is a hypothesis of the theorems that use it, never an axiom. -/
def UniqueKeys (s : SvmState) (a0 : UInt64) (n : Nat) : Prop :=
  ∀ j k, j < n → k < n → (0 < j → s.mem (walk s a0 j) = 0xff) → (0 < k → s.mem (walk s a0 k) = 0xff) →
    readPubkey s (walk s a0 j + 8) = readPubkey s (walk s a0 k + 8) → j = k

/-- The rule can be met: it holds of a list of one account, and of one whose later entries are all marked as repeats. -/
theorem uniqueKeys_of_repeats (s : SvmState) (a0 : UInt64) (n : Nat) (zero : ∀ x, s.mem x = 0) : UniqueKeys s a0 n := by
  intro j k _ _ first second _
  have no (i : Nat) (h : 0 < i → s.mem (walk s a0 i) = 0xff) : i = 0 := by
    rcases Nat.eq_zero_or_pos i with e | p
    · exact e
    · exact absurd ((zero _).symm.trans (h p)) (by decide)
  rw [no j first, no k second]

/-- **Accounts that `collectPaired` put in different places of the memory have different keys**, in the state it leaves. -/
theorem keys_distinct {s t : SvmState} {a0 arr count aliases : UInt64} {done : Unit} (up : Upward s a0 count.toNat)
    (sound : Sound aliases) (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (some' : 0 < count.toNat)
    (h : collectPaired a0 arr count aliases s = .ok done t) (unique : UniqueKeys s a0 count.toNat)
    (i j : UInt64) (li : i.toNat < count.toNat) (lj : j.toNat < count.toNat)
    (other : t.readU64 (arr + 8 * i) ≠ t.readU64 (arr + 8 * j)) :
    readPubkey t (t.readU64 (arr + 8 * i) + 8) ≠ readPubkey t (t.readU64 (arr + 8 * j) + 8) := by
  unfold collectPaired at h
  obtain ⟨_, u, st, h⟩ := bind_ok.mp h
  obtain rfl := store64_ok.mp st
  have z : arr + 0 = arr + 8 * 0 := rfl
  rw [z] at h
  obtain ⟨here, -, input⟩ := slot_write (u := s) (i := 0) (v := a0) fit (by simpa using some')
  obtain ⟨kept, filled⟩ := paired_listed up sound fit (count.toNat - 1) 1 _ t done (by simp) (by decide) input
    (fun k lk _ => by
      have : k = 0 := UInt64.toNat_inj.mp (by simp at lk ⊢; omega)
      subst this; exact .inl ⟨here, fun p => absurd p (by decide)⟩)
    (by rw [show (1 : UInt64).toNat - 1 = 0 from rfl]; exact h)
  have entry (i : UInt64) (li : i.toNat < count.toNat) : ∃ k, k < count.toNat ∧ t.readU64 (arr + 8 * i) = walk s a0 k ∧
      (0 < k → s.mem (walk s a0 k) = 0xff) := by
    rcases filled i li with ⟨e, m⟩ | ⟨p, d, -, e⟩
    · exact ⟨i.toNat, li, e, m⟩
    · have before := sound.earlier i p d
      rcases filled (twin aliases i) (by omega) with ⟨-, m⟩ | ⟨q, d', -, -⟩
      · exact ⟨(twin aliases i).toNat, by omega, e, m⟩
      · exact absurd (sound.first i p d q) d'
  obtain ⟨j1, l1, e1, m1⟩ := entry i li
  obtain ⟨j2, l2, e2, m2⟩ := entry j lj
  have key (k : Nat) (l : k < count.toNat) : readPubkey t (walk s a0 k + 8) = readPubkey s (walk s a0 k + 8) := by
    have a := up.placed k l
    have big := a.2
    have e : (walk s a0 k + 8).toNat = (walk s a0 k).toNat + 8 := plus (by simp; omega)
    exact key_same (by omega) fun y low _ => kept y (by have := a.1; omega)
  rw [e1, e2] at other ⊢
  rw [key j1 l1, key j2 l2]
  exact fun same => other (by rw [unique j1 j2 l1 l2 m1 m2 same])

/-! ### The accounts of two handlers -/

/-- Positions that `collect` accepts hold different accounts. -/
theorem collect_apart {s t : SvmState} {a0 arr count : UInt64} {done : Unit} (up : Upward s a0 count.toNat)
    (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (some' : 0 < count.toNat) (h : collect a0 arr count s = .ok done t)
    (i j : UInt64) (li : i.toNat < count.toNat) (lj : j.toNat < count.toNat) (other : i ≠ j) :
    t.readU64 (arr + 8 * i) ≠ t.readU64 (arr + 8 * j) :=
  fun same => other (collect_distinct up fit some' h i j li lj same)

/-- In `CollectRequest`, the user's share account (position 6) is neither the quote escrow (3) nor the user's quote
    account (5): it may only be the share mint (8). -/
theorem collect_request_apart {s t : SvmState} {a0 arr : UInt64} {done : Unit} (up : Upward s a0 10)
    (fit : arr.toNat + 80 ≤ ACC_MEM_LO.toNat) (h : collectPaired a0 arr 10 collectAliases s = .ok done t) :
    t.readU64 (arr + 8 * 3) ≠ t.readU64 (arr + 8 * 6) ∧ t.readU64 (arr + 8 * 5) ≠ t.readU64 (arr + 8 * 6) := by
  have apart (i : UInt64) (li : i.toNat < 10) (other : i ≠ 6) (no : twin collectAliases i ≠ 6)
      (no' : twin collectAliases 6 ≠ i) : t.readU64 (arr + 8 * i) ≠ t.readU64 (arr + 8 * 6) := fun same => by
    rcases paired_distinct (count := 10) up sound_collect fit (by decide) h i 6 li (by decide) same with e | ⟨-, e⟩ | ⟨-, e⟩
    · exact other e
    · exact no e
    · exact no' e
  exact ⟨apart 3 (by decide) (by decide) (by decide) (by decide), apart 5 (by decide) (by decide) (by decide) (by decide)⟩

/-- **`CollectRequest`: at each of its two orders the destination belongs to the user**, if a called program writes only
    what it is given as writable and neither the quote escrow nor the user's quote account has the key of the user's share
    account. `collect_request_apart` and `keys_distinct` give the two statements about keys. -/
theorem collect_request_owner {arr program : UInt64} {s : SvmState} (i : Input s arr 10) (own : Near s program)
    (room : 2048 ≤ s.stackSp.toNat) (declared : WritesDeclared s arr 10 (s.readU64 (arr + 8 * 6)))
    (escrow : readPubkey s (s.readU64 (arr + 8 * 3) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * 6) + 8))
    (quoteAccount : readPubkey s (s.readU64 (arr + 8 * 5) + 8) ≠ readPubkey s (s.readU64 (arr + 8 * 6) + 8)) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    let user := readPubkey s (a 2 + 88 + Req.user)
    Runs (paidTo ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩ user ++
        paidTo ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩ user)
      (fun t => Collected s t program a) (collectRequest arr program) s := by
  intro a user
  have h := collect_request (program := program) i own room
  refine ⟨makes_weaker h.1 ?_, h.2⟩
  have second : Weaker
      (if s.readU64 (a 2 + 88 + Req.owedShares) = 0 then [] else
        [fun m i => Asks ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩ m i ∧
          ((s.readU64 (a 2 + 88 + Req.owedQuote) ≠ 0 →
              KeepsOwner s (OnInput s (Asks ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩)) (a 6)) →
            ownerIn m (a 6) = user)])
      (paidTo ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩ user) := by
    unfold paidTo
    dsimp only
    split
    · exact .nil
    · exact .cons (fun _ _ q => ⟨q.1, q.2 fun _ => keeps_transfer declared ⟨3, by decide, rfl⟩ ⟨7, by decide, rfl⟩ ⟨5, by decide, rfl⟩ ⟨1, by decide, rfl⟩
        escrow quoteAccount⟩) .nil
  unfold paidTo at second ⊢
  dsimp only at second ⊢
  split
  · exact second
  · exact .cons (fun _ _ q => q) second

/-- In `ExecuteLpRequest`, which has 20 or 21 accounts, those at different positions are different, but for positions 15
    and 0. So the destination of a deposit's rest (position 16) is none of the others. -/
theorem execute_apart {s t : SvmState} {a0 arr count : UInt64} {done : Unit} (up : Upward s a0 count.toNat)
    (fit : arr.toNat + 8 * count.toNat ≤ ACC_MEM_LO.toNat) (some' : 0 < count.toNat) (few : count.toNat ≤ 255)
    (h : collectPaired a0 arr count executeAliases s = .ok done t)
    (i j : UInt64) (li : i.toNat < count.toNat) (lj : j.toNat < count.toNat) (other : i ≠ j)
    (pair : ¬ (i = 15 ∧ j = 0)) (pair' : ¬ (i = 0 ∧ j = 15)) : t.readU64 (arr + 8 * i) ≠ t.readU64 (arr + 8 * j) := by
  intro same
  have only (x y : UInt64) (p : 0 < x.toNat) (q : twin executeAliases x = y) (ly : y.toNat < count.toNat) : x = 15 ∧ y = 0 := by
    have no : twin executeAliases x ≠ 0xff := fun e => by
      have : y.toNat = 255 := by rw [← q, e]; rfl
      omega
    have is : x = 15 := by
      rcases twin_of _ _ no with e | e
      · exact e.symm.trans (by decide)
      · have z : x = 0 := e.symm.trans (by decide)
        subst z; exact absurd p (by decide)
    exact ⟨is, by rw [← q, is]; decide⟩
  rcases paired_distinct up sound_execute fit some' h i j li lj same with e | ⟨p, q⟩ | ⟨p, q⟩
  · exact other e
  · exact pair (only i j p q lj)
  · have := only j i p q li
    exact pair' ⟨this.2, this.1⟩

/-- In `RedeemResolved`, the quote account (15) is neither the share account that is burned from (14) nor the share
    mint (2): the two conditions of `redeem_resolved` about the owner at the payment. -/
theorem redeem_resolved_apart {s t : SvmState} {a0 arr : UInt64} {done : Unit} (up : Upward s a0 16)
    (fit : arr.toNat + 128 ≤ ACC_MEM_LO.toNat) (h : collect a0 arr 16 s = .ok done t) :
    t.readU64 (arr + 8 * 15) ≠ t.readU64 (arr + 8 * 14) ∧ t.readU64 (arr + 8 * 15) ≠ t.readU64 (arr + 8 * 2) :=
  ⟨collect_apart (count := 16) up fit (by decide) h 15 14 (by decide) (by decide) (by decide),
    collect_apart (count := 16) up fit (by decide) h 15 2 (by decide) (by decide) (by decide)⟩

/-! ### The orders that change shares -/

/-- A mint or a burn of shares keeps the token owner of an account whose key is neither that of the share mint nor that
    of the share account it names, in calls that name their writable accounts by the keys of `s`. The share account, the
    share mint and the pool are accounts of the transaction. -/
theorem keeps_shares {s : SvmState} {arr : UInt64} {n : Nat} {P : UInt64 → UInt64} {tokens op amount x : UInt64}
    (w : WritesDeclared s arr n x)
    (holder : ∃ j : UInt64, j.toNat < n ∧ tokens = s.readU64 (arr + 8 * j))
    (mint : ∃ j : UInt64, j.toNat < n ∧ P Blk.shareMint = s.readU64 (arr + 8 * j))
    (pool : ∃ j : UInt64, j.toNat < n ∧ P Blk.pool = s.readU64 (arr + 8 * j))
    (holder' : readPubkey s (tokens + 8) ≠ readPubkey s (x + 8)) (mint' : readPubkey s (P Blk.shareMint + 8) ≠ readPubkey s (x + 8)) :
    KeepsOwner s (OnInput s (Placed (LpPool.shares P tokens op amount))) x := by
  refine keeps_order w (fun a member => ?_) fun a member writable => ?_
  · simp only [LpPool.shares, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only; split <;> assumption
    · dsimp only; split <;> assumption
    · exact pool
  · simp only [LpPool.shares, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only; split <;> assumption
    · dsimp only; split <;> assumption
    · exact absurd rfl writable

end PerpUpG0003.LpDistinct
