/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Transition model of the Register (INTERFACE.md sections 5.1, 6, 6.1, 6.2 and 14) and the Register
  theorems of section 17: TH-1, 2, 3, 6, 8, 10, 12 and the Register part of TH-9.

  The theorems speak about this model. Under the stated runtime, input and reachable-state agreement hypotheses,
  `RegisterRefines.lean` connects successful runs of the draft-instantiated `reserveCurve` and `commitGraduation` handlers
  to their corresponding model steps. Other instructions and compiled binaries remain outside this result.

  Modelling choices
  * One step is one successful instruction or the passing of time. A failed instruction changes
    nothing. The model is meant to accept every step the program accepts, so that the states
    between and inside transactions are among the reachable ones. That is an argument from the list
    below, not a theorem: nothing in this file is proved about the program.
  * A release is its sequence; its record exists at one address only. Sequence 0 means "no head".
  * A curve is the pair (mint, epoch), the seeds of its address. `signer` is the curve that signed;
    that a signature proves the address is an assumption about the runtime.
  * The slot and the market record of a mint and epoch are found by their seeds, so account
    substitution (1252, 1260, 1270, 1276) is outside the model.
  * `bound` of a reservation is what the Register reads in the funding curve named by the slot: the
    release its holders bought into, 0 for none. That the Curve writes it correctly is TH-32.
  * A created account stays. The Register closes none and refuses to leave one without lamports.
  * The answers of Verifier and Wrapper are not modelled: a step may assume that they accept.
  * `opened` is a ghost: the reservations that ever succeeded. No instruction reads it.

  Conditions of the program that the model leaves out. Every instruction also checks its data length,
  account list, privileges and the config account; every creation also needs funding.
  * Initialize: bootstrap key, ranges of target, fee and notice, operator not zero. `start` takes
    any operator and any notice. `ValidStart` states the two bounds the model can express.
  * SetParams: the whole instruction, with its version arithmetic. It changes two settings that no
    other instruction of the Register reads.
  * ProposeOperator: the key is not zero; now + 604,800 fits a signed 64-bit time (1275). Time is
    unbounded here. `ValidClock` states the bound.
  * AcceptOperator: which account stands for the pending release, and its record check.
  * ProposeRelease: interfaces, evidence offsets, frozen programs, collateral, Verifier and Wrapper
    answers, manifest, the address of the new record, and now + notice fitting a signed 64-bit time.
  * ActivateRelease, CancelRelease: the structure of the record. For a cancellation the model does not
    ask for status pending either: in a reachable state the pending release has it (GovInv).
  * ReserveCurve: creation of the slot and the search of the bump of the market record.
  * CommitGraduation: creation and address of the market record.
  * MarkResolved: the slot of the resolution is not stored; record, status and Verifier of the
    market's release, and the Verifier's answer.
  * RecommendMarket: the same release checks, the market's bindings and the Verifier's answer.
  * ClearRecommendation: nothing further.
  * MarkEmptied: the release checks and the market's bindings; the Verifier's answer is a parameter of the instruction,
    and no theorem connects it with the call the program makes (RegisterEmptied.lean gives that call).
-/

namespace PerpUpG0004.RegisterModel

abbrev Key := Nat
abbrev Mint := Nat
abbrev CurveId := Nat × Nat

def maxEpoch : Nat := 65535
def maxU32 : Nat := 4294967295
def maxU64 : Nat := 18446744073709551615
def proposalMaxSeconds : Int := 604800

inductive Status | pending | activated | cancelled
  deriving DecidableEq

structure Release where
  status : Status
  predecessor : Nat
  eligibleAt : Int

structure Slot where
  lastEpoch : Nat
  funding : Option CurveId
  lastInstance : Option Nat
  recommended : Option Nat
  lastReleaseSeq : Nat
  committed : Nat

/-- What a graduation binds permanently. -/
structure Bindings where
  market : Key
  aux : Key
  pool : Key
  shareMint : Key
  evidence : Key
  unitId : Nat

structure Market where
  curve : CurveId
  releaseSeq : Nat
  bindings : Bindings
  committedAt : Nat
  resolved : Bool
  emptied : Bool

structure State where
  now : Int
  operator : Key
  proposal : Option (Key × Int)
  head : Nat
  nextSequence : Nat
  pending : Option Nat
  notice : Nat
  release : Nat → Option Release
  slot : Mint → Option Slot
  market : Mint → Nat → Option Market
  opened : Mint → Nat → Bool

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

def upd2 {α : Type} (f : Nat → Nat → α) (m e : Nat) (v : α) : Nat → Nat → α :=
  fun x y => if x = m ∧ y = e then v else f x y

theorem upd_apply {α : Type} (f : Nat → α) (k : Nat) (v : α) (x : Nat) : upd f k v x = if x = k then v else f x := rfl

theorem upd2_apply {α : Type} (f : Nat → Nat → α) (m e : Nat) (v : α) (x y : Nat) :
    upd2 f m e v x y = if x = m ∧ y = e then v else f x y := rfl

/-- The state after `Initialize`. -/
def start (now : Int) (operator : Key) (notice : Nat) : State where
  now := now
  operator := operator
  proposal := none
  head := 0
  nextSequence := 1
  pending := none
  notice := notice
  release := fun _ => none
  slot := fun _ => none
  market := fun _ _ => none
  opened := fun _ _ => false

/-- The bounds of `Initialize` that the model can express. -/
def ValidStart (operator : Key) (notice : Nat) : Prop := operator ≠ 0 ∧ notice ≤ 2592000

/-- Times at which neither the operator's expiry bound nor the end of a notice leaves i64. -/
def ValidClock (s : State) : Prop :=
  s.now + proposalMaxSeconds ≤ 9223372036854775807 ∧ s.now + s.notice ≤ 9223372036854775807

inductive Instr
  | wait (seconds : Nat)
  | proposeOperator (signer new : Key) (expiry : Int)
  | acceptOperator (signer : Key)
  | cancelOperator (signer : Key)
  | proposeRelease (signer : Key) (expectedHead : Nat)
  | activateRelease (signer : Key) (sequence : Nat)
  | cancelRelease (signer : Key) (sequence : Nat)
  | reserveCurve (signer : CurveId) (mint : Mint) (epoch bound : Nat)
  | commitGraduation (signer : CurveId) (mint : Mint) (epoch sequence : Nat) (b : Bindings) (slotNow : Nat)
  | markResolved (mint : Mint) (epoch : Nat)
  | recommendMarket (signer : Key) (mint : Mint) (epoch : Nat)
  | clearRecommendation (signer : Key) (mint : Mint)
  /-- `answer`: what the Verifier says, of the release and the bindings of the record, to whether the pool has no
      share left. Anyone may send the instruction. -/
  | markEmptied (mint : Mint) (epoch : Nat) (answer : Nat → Bindings → Bool)

def cancelIn (release : Nat → Option Release) (sequence : Nat) : Nat → Option Release :=
  upd release sequence ((release sequence).map fun r => { r with status := .cancelled })

theorem cancelIn_apply (release : Nat → Option Release) (sequence q : Nat) :
    cancelIn release sequence q =
      if q = sequence then (release sequence).map fun r => { r with status := .cancelled } else release q := rfl

/-- The last market of the slot was marked resolved or emptied, or a newer release is the head (1218). -/
def lastMarketDone (s : State) (m : Mint) (sl : Slot) : Bool :=
  match sl.lastInstance with
  | none => false
  | some e =>
    match s.market m e with
    | none => false
    | some r => r.resolved || decide (sl.lastReleaseSeq < s.head) || r.emptied

/-- The funding curve in the slot is bound to a release older than the head (1217). -/
def overtaken (s : State) (m : Mint) (sl : Slot) (bound : Nat) : Prop :=
  sl.funding = some (m, sl.lastEpoch) ∧ 0 < bound ∧ bound < s.head

instance (s : State) (m : Mint) (sl : Slot) (bound : Nat) : Decidable (overtaken s m sl bound) := by unfold overtaken; infer_instance

def reserved (s : State) (m : Mint) (e : Nat) (sl : Slot) : State :=
  { s with slot := upd s.slot m (some { sl with lastEpoch := e, funding := some (m, e) }), opened := upd2 s.opened m e true }

def newSlot : Slot :=
  { lastEpoch := 0, funding := none, lastInstance := none, recommended := none, lastReleaseSeq := 0, committed := 0 }

/-- One instruction; `none` is a refusal. `SetParams` is left out: it changes two settings that no
    other instruction of the Register reads. -/
def step (s : State) : Instr → Option State
  | .wait seconds => some { s with now := s.now + seconds }
  | .proposeOperator signer new expiry =>
    if signer = s.operator ∧ new ≠ s.operator ∧ s.now < expiry ∧ expiry ≤ s.now + proposalMaxSeconds then
      some { s with proposal := some (new, expiry) }
    else none
  | .acceptOperator signer =>
    match s.proposal with
    | none => none
    | some (key, expiry) =>
      if s.now < expiry ∧ signer = key then
        some { s with
          operator := key, proposal := none, pending := none,
          release := match s.pending with | none => s.release | some p => cancelIn s.release p }
      else none
  | .cancelOperator signer =>
    if signer = s.operator then some { s with proposal := none } else none
  | .proposeRelease signer expectedHead =>
    if signer = s.operator ∧ expectedHead = s.head ∧ s.pending = none ∧ s.nextSequence < maxU64 then
      some { s with
        release := upd s.release s.nextSequence (some ⟨.pending, s.head, s.now + s.notice⟩),
        pending := some s.nextSequence, nextSequence := s.nextSequence + 1 }
    else none
  | .activateRelease signer sequence =>
    match s.release sequence with
    | none => none
    | some r =>
      if signer = s.operator ∧ s.pending = some sequence ∧ r.status = .pending ∧ r.eligibleAt ≤ s.now ∧ r.predecessor = s.head then
        some { s with head := sequence, pending := none, release := upd s.release sequence (some { r with status := .activated }) }
      else none
  | .cancelRelease signer sequence =>
    if signer = s.operator ∧ s.pending = some sequence then
      some { s with pending := none, release := cancelIn s.release sequence }
    else none
  | .reserveCurve signer m e bound =>
    if s.head = 0 ∨ signer ≠ (m, e) then none else
    match s.slot m with
    | none => if e = 0 then some (reserved s m e newSlot) else none
    | some sl =>
      if sl.lastEpoch < maxEpoch ∧ e = sl.lastEpoch + 1 ∧
          ((sl.funding = none ∧ lastMarketDone s m sl = true) ∨ overtaken s m sl bound) then
        some (reserved s m e sl)
      else none
  | .commitGraduation signer m e sequence b slotNow =>
    if s.head = 0 ∨ signer ≠ (m, e) then none else
    match s.slot m, s.release sequence with
    | some sl, some r =>
      if r.status = .activated ∧ s.market m e = none ∧ sl.committed < maxU32 then
        if sl.funding = some signer then
          if sl.lastEpoch = e then
            some { s with
              slot := upd s.slot m (some { sl with
                funding := none, lastInstance := some e, lastReleaseSeq := sequence, committed := sl.committed + 1 }),
              market := upd2 s.market m e (some ⟨signer, sequence, b, slotNow, false, false⟩) }
          else none
        else if e < sl.lastEpoch then
          some { s with
            slot := upd s.slot m (some { sl with committed := sl.committed + 1 }),
            market := upd2 s.market m e (some ⟨signer, sequence, b, slotNow, false, false⟩) }
        else none
      else none
    | _, _ => none
  | .markResolved m e =>
    match s.slot m, s.market m e with
    | some sl, some r =>
      if r.resolved = false then
        some { s with
          market := upd2 s.market m e (some { r with resolved := true }),
          slot := upd s.slot m (some { sl with recommended := if sl.recommended = some e then none else sl.recommended }) }
      else none
    | _, _ => none
  | .recommendMarket signer m e =>
    match s.slot m, s.market m e with
    | some sl, some r =>
      if signer = s.operator ∧ r.resolved = false ∧ r.emptied = false then
        some { s with slot := upd s.slot m (some { sl with recommended := some e }) }
      else none
    | _, _ => none
  | .clearRecommendation signer m =>
    match s.slot m with
    | some sl =>
      if signer = s.operator then some { s with slot := upd s.slot m (some { sl with recommended := none }) } else none
    | none => none
  -- Sent by anyone, and refused unless the Verifier asserts that the pool has no share.
  | .markEmptied m e answer =>
    match s.slot m, s.market m e with
    | some sl, some r =>
      if r.emptied = false ∧ answer r.releaseSeq r.bindings = true then
        some { s with
          market := upd2 s.market m e (some { r with emptied := true }),
          slot := upd s.slot m (some { sl with recommended := if sl.recommended = some e then none else sl.recommended }) }
      else none
    | _, _ => none

inductive Reachable : State → Prop
  | start (now : Int) (operator : Key) (notice : Nat) : Reachable (start now operator notice)
  | next {s t : State} (i : Instr) : Reachable s → step s i = some t → Reachable t

/-- A curve is funding from its reservation until its market record exists. -/
def Funding (s : State) (m : Mint) (e : Nat) : Prop :=
  s.opened m e = true ∧ s.market m e = none

/-! ### Invariants -/

/-- Release records, head and pending proposal. -/
structure GovInv (s : State) : Prop where
  next : 0 < s.nextSequence ∧ s.head < s.nextSequence
  fresh : ∀ q, s.nextSequence ≤ q → s.release q = none
  headActive : s.head ≠ 0 → (s.release s.head).map (·.status) = some .activated
  active : ∀ q r, s.release q = some r → r.status = .activated → 0 < q ∧ q ≤ s.head
  pending : ∀ p, s.pending = some p → s.head < p ∧ p < s.nextSequence ∧
    (s.release p).map (·.status) = some .pending ∧ (s.release p).map (·.predecessor) = some s.head

/-- What holds for the slot of mint `m`, given its market records, its reservations and the head. -/
structure SlotInv (m : Mint) (head : Nat) (sl : Slot) (market : Nat → Option Market) (opened : Nat → Bool) : Prop where
  bound : sl.lastEpoch ≤ maxEpoch
  opened : ∀ e, opened e = true ↔ e ≤ sl.lastEpoch
  holder : sl.funding = none ∨ sl.funding = some (m, sl.lastEpoch)
  later : ∀ e, sl.lastEpoch < e → market e = none
  held : sl.funding ≠ none → market sl.lastEpoch = none
  record : ∀ e r, market e = some r → r.curve = (m, e) ∧ 0 < r.releaseSeq ∧ r.releaseSeq ≤ head
  lastFree : sl.funding = none → sl.lastInstance = some sl.lastEpoch
  lastExists : ∀ e, sl.lastInstance = some e → market e ≠ none
  lastSeq : ∀ e r, sl.lastInstance = some e → market e = some r → sl.lastReleaseSeq = r.releaseSeq

/-- Without a slot there is neither a reservation nor a market record. -/
def MintInv (s : State) (m : Mint) : Prop :=
  match s.slot m with
  | none => ∀ e, s.opened m e = false ∧ s.market m e = none
  | some sl => SlotInv m s.head sl (s.market m) (s.opened m)

theorem gov_start (now : Int) (op : Key) (n : Nat) : GovInv (start now op n) := by
  constructor <;> simp [start]

theorem mint_start (now : Int) (op : Key) (n : Nat) (m : Mint) : MintInv (start now op n) m := by
  simp [MintInv, start]

theorem gov_step {s t : State} (h : GovInv s) (i : Instr) (hs : step s i = some t) : GovInv t := by
  obtain ⟨h1, h2, h3, h5, h4⟩ := h
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs
       constructor <;> simp only [reserved, upd_apply, cancelIn_apply] <;> grind [Option.map_eq_some_iff])

theorem upd_same {α : Type} (f : Nat → α) (k : Nat) (v : α) : upd f k v k = v := by simp [upd]

theorem upd_other {α : Type} (f : Nat → α) {k x : Nat} (v : α) (h : x ≠ k) : upd f k v x = f x := by simp [upd, h]

theorem upd2_same {α : Type} (f : Nat → Nat → α) (m e : Nat) (v : α) : upd2 f m e v m = upd (f m) e v := by
  funext y; simp [upd, upd2]

theorem upd2_other {α : Type} (f : Nat → Nat → α) {m x : Nat} (e : Nat) (v : α) (h : x ≠ m) : upd2 f m e v x = f x := by
  funext y; simp [upd2, h]

theorem SlotInv.newer_head {m : Mint} {head head' : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) (hh : head ≤ head') : SlotInv m head' sl mk op :=
  { h with record := fun e r hr => ⟨(h.record e r hr).1, (h.record e r hr).2.1, Nat.le_trans (h.record e r hr).2.2 hh⟩ }

theorem SlotInv.recommend {m : Mint} {head : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) (x : Option Nat) : SlotInv m head { sl with recommended := x } mk op :=
  ⟨h.bound, h.opened, h.holder, h.later, h.held, h.record, h.lastFree, h.lastExists, h.lastSeq⟩

theorem SlotInv.first (m : Mint) (head : Nat) {mk : Nat → Option Market} {op : Nat → Bool}
    (h : ∀ e, op e = false ∧ mk e = none) :
    SlotInv m head { newSlot with lastEpoch := 0, funding := some (m, 0) } mk (upd op 0 true) := by
  constructor <;> (try simp only [newSlot, upd_apply]) <;> grind [newSlot]

theorem SlotInv.next {m : Mint} {head : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) (hb : sl.lastEpoch < maxEpoch) :
    SlotInv m head { sl with lastEpoch := sl.lastEpoch + 1, funding := some (m, sl.lastEpoch + 1) } mk (upd op (sl.lastEpoch + 1) true) where
  bound := hb
  opened e := by have := h.opened e; simp only [upd_apply]; grind
  holder := .inr rfl
  later e x := h.later e (by simp only at x; omega)
  held _ := h.later _ (Nat.lt_succ_self _)
  record := h.record
  lastFree x := by simp at x
  lastExists := h.lastExists
  lastSeq := h.lastSeq

/-- The holder of the slot graduates into the activated release `q`. -/
theorem SlotInv.graduate {m : Mint} {head q : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) (hq : 0 < q ∧ q ≤ head) (b : Bindings) (slotNow : Nat) :
    SlotInv m head { sl with funding := none, lastInstance := some sl.lastEpoch, lastReleaseSeq := q, committed := sl.committed + 1 }
      (upd mk sl.lastEpoch (some ⟨(m, sl.lastEpoch), q, b, slotNow, false, false⟩)) op where
  bound := h.bound
  opened := h.opened
  holder := .inl rfl
  later e x := by have := h.later e x; simp only [upd_apply]; grind
  held x := by simp at x
  record e r := by have := h.record e r; simp only [upd_apply]; grind
  lastFree _ := rfl
  lastExists e := by simp only [upd_apply]; grind
  lastSeq e r := by simp only [upd_apply]; grind

/-- An overtaken curve of epoch `e` graduates; the slot stays with the later epoch. -/
theorem SlotInv.graduateOvertaken {m : Mint} {head q : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) {e : Nat} (he : e < sl.lastEpoch) (hn : mk e = none) (hq : 0 < q ∧ q ≤ head) (b : Bindings) (slotNow : Nat) :
    SlotInv m head { sl with committed := sl.committed + 1 } (upd mk e (some ⟨(m, e), q, b, slotNow, false, false⟩)) op where
  bound := h.bound
  opened := h.opened
  holder := h.holder
  later x y := by have := h.later x y; simp only [upd_apply]; grind
  held x := by have := h.held x; simp only [upd_apply]; grind
  record x r := by have := h.record x r; simp only [upd_apply]; grind
  lastFree := h.lastFree
  lastExists x := by have := h.lastExists x; simp only [upd_apply]; grind
  lastSeq x r := by have := h.lastExists x; have := h.lastSeq x r; simp only [upd_apply]; grind

theorem SlotInv.resolve {m : Mint} {head : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) {e : Nat} {r : Market} (hr : mk e = some r) :
    SlotInv m head sl (upd mk e (some { r with resolved := true })) op where
  bound := h.bound
  opened := h.opened
  holder := h.holder
  later x y := by have := h.later x y; simp only [upd_apply]; grind
  held x := by have := h.held x; simp only [upd_apply]; grind
  record x y := by have := h.record x y; have := h.record e r hr; simp only [upd_apply]; grind
  lastFree := h.lastFree
  lastExists x := by have := h.lastExists x; simp only [upd_apply]; grind
  lastSeq x y := by have := h.lastSeq x y; have := h.lastSeq e r; simp only [upd_apply]; grind

theorem SlotInv.empty {m : Mint} {head : Nat} {sl : Slot} {mk : Nat → Option Market} {op : Nat → Bool}
    (h : SlotInv m head sl mk op) {e : Nat} {r : Market} (hr : mk e = some r) :
    SlotInv m head sl (upd mk e (some { r with emptied := true })) op where
  bound := h.bound
  opened := h.opened
  holder := h.holder
  later x y := by have := h.later x y; simp only [upd_apply]; grind
  held x := by have := h.held x; simp only [upd_apply]; grind
  record x y := by have := h.record x y; have := h.record e r hr; simp only [upd_apply]; grind
  lastFree := h.lastFree
  lastExists x := by have := h.lastExists x; simp only [upd_apply]; grind
  lastSeq x y := by have := h.lastSeq x y; have := h.lastSeq e r; simp only [upd_apply]; grind

/-- Instructions that leave slots, records and reservations alone and never lower the head. -/
theorem mint_frame {s t : State} {m : Mint} (h : MintInv s m) (hs : t.slot m = s.slot m) (hm : t.market m = s.market m)
    (ho : t.opened m = s.opened m) (hh : s.head ≤ t.head) : MintInv t m := by
  unfold MintInv at *
  rw [hs, hm, ho]
  split at h
  · exact h
  · exact h.newer_head hh

theorem MintInv.of_slot {s : State} {m : Mint} {sl : Slot} (h : MintInv s m) (hs : s.slot m = some sl) :
    SlotInv m s.head sl (s.market m) (s.opened m) := by
  unfold MintInv at h; rw [hs] at h; exact h

theorem MintInv.of_absent {s : State} {m : Mint} (h : MintInv s m) (hs : s.slot m = none) (e : Nat) :
    s.opened m e = false ∧ s.market m e = none := by
  unfold MintInv at h; rw [hs] at h; exact h e

theorem head_never_falls {s t : State} (g : GovInv s) {i : Instr} (hs : step s i = some t) : s.head ≤ t.head := by
  have := g.pending
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; simp only [reserved]; grind)

/-- Every step keeps the invariant of every mint. -/
theorem mint_step {s t : State} (m : Mint) (g : GovInv s) (h : MintInv s m) (i : Instr) (hs : step s i = some t) : MintInv t m := by
  have hh := head_never_falls g hs
  cases i with
  | wait | proposeOperator | acceptOperator | cancelOperator | proposeRelease | activateRelease | cancelRelease =>
    simp only [step] at hs
    repeat' split at hs
    all_goals first
      | contradiction
      | (cases hs; exact mint_frame h rfl rfl rfl hh)
  | reserveCurve signer m' e bound =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      · contradiction
      split at hs
      next hsl =>
        split at hs
        next he =>
          cases hs; subst he
          have := SlotInv.first m s.head (h.of_absent hsl)
          simpa [MintInv, reserved, upd_same, upd2_same] using this
        · contradiction
      next sl hsl =>
        split at hs
        next hc =>
          obtain ⟨hb, he, -⟩ := hc
          cases hs; subst he
          have := (h.of_slot hsl).next hb
          simpa [MintInv, reserved, upd_same, upd2_same] using this
        · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) rfl (upd2_other _ _ _ hm) hh)
  | commitGraduation signer m' e q b slotNow =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      · contradiction
      next hc =>
      split at hs
      next sl r hsl hr =>
        split at hs
        next hx =>
          obtain ⟨ha, hn, -⟩ := hx
          have hs' : signer = (m, e) := by simpa using (not_or.1 hc).2
          have hq := g.active q r hr ha
          subst hs'
          split at hs
          next hf =>
            split at hs
            next he =>
              cases hs; subst he
              have := (h.of_slot hsl).graduate hq b slotNow
              simpa [MintInv, upd_same, upd2_same] using this
            · contradiction
          next =>
            split at hs
            next he =>
              cases hs
              have := (h.of_slot hsl).graduateOvertaken he hn hq b slotNow
              simpa [MintInv, upd_same, upd2_same] using this
            · contradiction
        · contradiction
      · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) (upd2_other _ _ _ hm) rfl hh)
  | markResolved m' e =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      next sl r hsl hr =>
        split at hs
        · cases hs
          have := ((h.of_slot hsl).resolve hr).recommend (if sl.recommended = some e then none else sl.recommended)
          simpa [MintInv, upd_same, upd2_same] using this
        · contradiction
      · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) (upd2_other _ _ _ hm) rfl hh)
  | markEmptied m' e answer =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      next sl r hsl hr =>
        split at hs
        · cases hs
          have := ((h.of_slot hsl).empty hr).recommend (if sl.recommended = some e then none else sl.recommended)
          simpa [MintInv, upd_same, upd2_same] using this
        · contradiction
      · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) (upd2_other _ _ _ hm) rfl hh)
  | recommendMarket signer m' e =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      next sl r hsl hr =>
        split at hs
        · cases hs
          simpa [MintInv, upd_same] using (h.of_slot hsl).recommend (some e)
        · contradiction
      · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) rfl rfl hh)
  | clearRecommendation signer m' =>
    by_cases hm : m = m'
    · subst hm
      simp only [step] at hs
      split at hs
      next sl hsl =>
        split at hs
        · cases hs
          simpa [MintInv, upd_same] using (h.of_slot hsl).recommend none
        · contradiction
      · contradiction
    · simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs; exact mint_frame h (upd_other _ _ hm) rfl rfl hh)

theorem reachable_inv {s : State} (h : Reachable s) : GovInv s ∧ ∀ m, MintInv s m := by
  induction h with
  | start now op n => exact ⟨gov_start now op n, mint_start now op n⟩
  | next i _ hs ih => exact ⟨gov_step ih.1 i hs, fun m => mint_step m ih.1 (ih.2 m) i hs⟩

/-! ### TH-1 -/

/-- The slot names the funding curve of the last epoch, and only that one. Every other funding curve
    of the mint is of an earlier epoch: it was overtaken. -/
theorem th1_slot_names_funding_curve {s : State} (h : Reachable s) (m : Mint) (e : Nat) :
    Funding s m e ↔ ∃ sl, s.slot m = some sl ∧
      (sl.funding = some (m, e) ∨ (e < sl.lastEpoch ∧ s.market m e = none)) := by
  have i := (reachable_inv h).2 m
  cases hsl : s.slot m with
  | none => have := i.of_absent hsl e; unfold Funding; grind
  | some sl =>
    have j := i.of_slot hsl
    have a := j.opened e
    have b := j.held
    have c := j.holder
    have d := j.lastFree
    have x := j.lastExists sl.lastEpoch
    unfold Funding
    constructor
    · intro ⟨p, q⟩
      have := a.1 p
      by_cases y : e = sl.lastEpoch
      · subst y; refine ⟨sl, rfl, .inl ?_⟩; grind
      · exact ⟨sl, rfl, .inr ⟨by omega, q⟩⟩
    · rintro ⟨sl', hs, p⟩
      cases hs
      rcases p with p | ⟨p, q⟩
      · rcases c with c | c
        · rw [c] at p; cases p
        · rw [c] at p; cases p; exact ⟨a.2 (Nat.le_refl _), b (by simp [c])⟩
      · exact ⟨a.2 (by omega), q⟩

/-- Of all funding curves of a mint only the one of the last epoch holds the slot. -/
theorem th1_one_curve_holds_the_slot {s : State} (h : Reachable s) {m : Mint} {sl : Slot} (hs : s.slot m = some sl) {e : Nat}
    (hf : sl.funding = some (m, e)) : e = sl.lastEpoch ∧ Funding s m e := by
  refine ⟨?_, (th1_slot_names_funding_curve h m e).2 ⟨sl, hs, .inl hf⟩⟩
  have := (((reachable_inv h).2 m).of_slot hs).holder
  grind

/-! ### TH-2 -/

/-- A reservation succeeds only for an epoch never reserved before, after every smaller one, and
    never above 65,535. Epoch 0 is therefore the first and each later one is the next. -/
theorem th2_epochs_in_order {s t : State} (h : Reachable s) {c : CurveId} {m : Mint} {e bound : Nat}
    (hs : step s (.reserveCurve c m e bound) = some t) :
    e ≤ maxEpoch ∧ (∀ e', s.opened m e' = true ↔ e' < e) ∧ (∀ e', t.opened m e' = true ↔ e' ≤ e) := by
  have i := (reachable_inv h).2 m
  simp only [step] at hs
  split at hs
  · contradiction
  split at hs
  next hsl =>
    have a := i.of_absent hsl
    split at hs
    · cases hs
      simp only [reserved, upd2_apply, maxEpoch]
      grind
    · contradiction
  next sl hsl =>
    have a := (i.of_slot hsl).opened
    split at hs
    · cases hs
      simp only [reserved, upd2_apply]
      grind
    · contradiction

/-- Only a reservation signed by the curve itself adds an epoch, and no instruction removes one. -/
theorem th2_only_reservations_open {s t : State} {i : Instr} (hs : step s i = some t) (m : Mint) (e : Nat) :
    (s.opened m e = true → t.opened m e = true) ∧
    (s.opened m e = false → t.opened m e = true → ∃ bound, i = .reserveCurve (m, e) m e bound) := by
  cases i with
  | reserveCurve signer mint epoch bound =>
    simp only [step] at hs
    refine ⟨?_, fun h0 h1 => ⟨bound, ?_⟩⟩ <;> (repeat' split at hs) <;>
      first
      | contradiction
      | (cases hs; simp only [reserved, upd2_apply] at *; grind)
  | _ =>
    simp only [step] at hs
    (repeat' split at hs) <;>
      first
      | contradiction
      | (cases hs; grind)

/-- After epoch 65,535 no reservation of the mint succeeds. -/
theorem th2_no_wraparound {s : State} (h : Reachable s) {m : Mint} (hm : s.opened m maxEpoch = true) (c : CurveId) (e bound : Nat) :
    step s (.reserveCurve c m e bound) = none := by
  cases hs : step s (.reserveCurve c m e bound) with
  | none => rfl
  | some t =>
    have := th2_epochs_in_order h hs
    have := (this.2.1 maxEpoch).1 hm
    omega

/-! ### TH-3 -/

/-- A funding curve stops funding only by its own graduation. -/
theorem th3_consumed_only_by_graduation {s t : State} {i : Instr} (hs : step s i = some t) {m : Mint} {e : Nat}
    (a : Funding s m e) (b : ¬ Funding t m e) :
    ∃ sequence bindings slotNow, i = .commitGraduation (m, e) m e sequence bindings slotNow := by
  unfold Funding at a b
  cases i with
  | commitGraduation c m' e' q b' n =>
    have k : c = (m, e) ∧ m' = m ∧ e' = e := by
      simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs
           have hk : m = m' ∧ e = e' := by
             by_cases h : m = m' ∧ e = e'
             · exact h
             · refine absurd ?_ b
               simpa only [upd2_apply, ite_eq_right h] using a
           obtain ⟨rfl, rfl⟩ := hk
           grind)
    obtain ⟨rfl, rfl, rfl⟩ := k
    exact ⟨_, _, _, rfl⟩
  | _ =>
    simp only [step] at hs
    repeat' split at hs
    all_goals first
      | contradiction
      | (cases hs; simp only [reserved, upd2_apply] at *; grind)

/-- A graduation creates the record of its own mint and epoch, which did not exist, and changes no
    other record; the curve was funding before and is not afterwards. -/
theorem th3_one_record {s t : State} (h : Reachable s) {c : CurveId} {m : Mint} {e q : Nat} {b : Bindings} {slotNow : Nat}
    (hs : step s (.commitGraduation c m e q b slotNow) = some t) :
    Funding s m e ∧ ¬ Funding t m e ∧ t.market m e = some ⟨(m, e), q, b, slotNow, false, false⟩ ∧
    ∀ m' e', (m', e') ≠ (m, e) → t.market m' e' = s.market m' e' := by
  have hf := th1_slot_names_funding_curve h m e
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | (cases hs; simp only [Funding, upd2_apply] at *; grind)

/-- No other instruction creates a market record. -/
theorem th3_records_only_by_graduation {s t : State} {i : Instr} (hs : step s i = some t) {m : Mint} {e : Nat}
    (a : s.market m e = none) (b : t.market m e ≠ none) :
    ∃ sequence bindings slotNow, i = .commitGraduation (m, e) m e sequence bindings slotNow := by
  cases i with
  | commitGraduation c m' e' q b' n =>
    have k : c = (m, e) ∧ m' = m ∧ e' = e := by
      simp only [step] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (cases hs
           have hk : m = m' ∧ e = e' := by
             by_cases h : m = m' ∧ e = e'
             · exact h
             · refine absurd ?_ b
               simpa only [upd2_apply, ite_eq_right h] using a
           obtain ⟨rfl, rfl⟩ := hk
           grind)
    obtain ⟨rfl, rfl, rfl⟩ := k
    exact ⟨_, _, _, rfl⟩
  | _ =>
    simp only [step] at hs
    repeat' split at hs
    all_goals first
      | contradiction
      | (cases hs; simp only [reserved, upd2_apply] at *; grind)

/-! ### TH-6 -/

inductive Steps : State → State → Prop
  | refl (s : State) : Steps s s
  | tail {s t u : State} (i : Instr) : Steps s t → step t i = some u → Steps s u

theorem th6_step {s t : State} {i : Instr} (hs : step s i = some t) {m : Mint} {e : Nat} {r : Market}
    (h : s.market m e = some r) :
    ∃ r', t.market m e = some r' ∧ r'.curve = r.curve ∧ r'.releaseSeq = r.releaseSeq ∧ r'.bindings = r.bindings ∧
      r'.committedAt = r.committedAt ∧ (r.resolved = true → r'.resolved = true) := by
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; simp only [reserved, upd2_apply] at *; grind)

/-- A record stays, with its curve, release, keys, unit and graduation slot, after any number of
    instructions; the resolved flag never returns to false. -/
theorem th6_bindings_never_change {s t : State} (st : Steps s t) {m : Mint} {e : Nat} {r : Market} (h : s.market m e = some r) :
    ∃ r', t.market m e = some r' ∧ r'.curve = r.curve ∧ r'.releaseSeq = r.releaseSeq ∧ r'.bindings = r.bindings ∧
      r'.committedAt = r.committedAt ∧ (r.resolved = true → r'.resolved = true) := by
  induction st with
  | refl => exact ⟨r, h, rfl, rfl, rfl, rfl, id⟩
  | tail i _ hs ih =>
    obtain ⟨r1, a1, b1, c1, d1, e1, f1⟩ := ih
    obtain ⟨r2, a2, b2, c2, d2, e2, f2⟩ := th6_step hs a1
    exact ⟨r2, a2, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1, fun x => f2 (f1 x)⟩

/-! ### The emptied flag -/

/-- No instruction clears the flag, and the record keeps everything a `MarkEmptied` does not set. -/
theorem emptied_step {s t : State} {i : Instr} (hs : step s i = some t) {m : Mint} {e : Nat} {r : Market}
    (h : s.market m e = some r) (gone : r.emptied = true) : ∃ r', t.market m e = some r' ∧ r'.emptied = true := by
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; simp only [reserved, upd2_apply] at *; grind)

/-- **emptied_is_permanent.** -/
theorem emptied_is_permanent {s t : State} (st : Steps s t) {m : Mint} {e : Nat} {r : Market} (h : s.market m e = some r)
    (gone : r.emptied = true) : ∃ r', t.market m e = some r' ∧ r'.emptied = true := by
  induction st with
  | refl => exact ⟨r, h, gone⟩
  | tail i _ hs ih =>
    obtain ⟨r1, a1, g1⟩ := ih
    exact emptied_step hs a1 g1

/-- **emptied_keeps_market.** `MarkEmptied` changes the flag of one record and at most takes the recommendation of
    exactly that market away. Keys, unit, curve, release and the resolved flag stay, as does everything else. -/
theorem emptied_keeps_market {s t : State} {m : Mint} {e : Nat} {answer : Nat → Bindings → Bool}
    (hs : step s (.markEmptied m e answer) = some t) :
    ∃ sl r, s.slot m = some sl ∧ s.market m e = some r ∧ r.emptied = false ∧
      t = { s with
        market := upd2 s.market m e (some { r with emptied := true }),
        slot := upd s.slot m (some { sl with recommended := if sl.recommended = some e then none else sl.recommended }) } := by
  simp only [step] at hs
  split at hs
  next sl r hsl hr =>
    split at hs
    next hg => cases hs; exact ⟨sl, r, hsl, hr, hg.1, rfl⟩
    · contradiction
  · contradiction

/-- **emptied_only_by_assertion** (in the model): a flag that is set was set before, or this step is a `MarkEmptied`
    of that market for which the Verifier asserted that the pool of the record has no share. -/
theorem emptied_only_by_assertion {s t : State} {i : Instr} (hs : step s i = some t) {m : Mint} {e : Nat} {r' : Market}
    (h : t.market m e = some r') (gone : r'.emptied = true) :
    (∃ r, s.market m e = some r ∧ r.emptied = true) ∨
      ∃ r answer, s.market m e = some r ∧ i = .markEmptied m e answer ∧ answer r.releaseSeq r.bindings = true := by
  cases i with
  | markEmptied m' e' answer =>
    simp only [step] at hs
    split at hs
    next sl r hsl hr =>
      split at hs
      next hg =>
        cases hs
        simp only [upd2_apply] at h
        split at h
        next same =>
          obtain ⟨rfl, rfl⟩ := same
          exact .inr ⟨r, answer, hr, rfl, hg.2⟩
        next => exact .inl ⟨r', h, gone⟩
      · contradiction
    · contradiction
  | _ =>
    simp only [step] at hs <;> (repeat' split at hs) <;>
      first
      | contradiction
      | (cases hs; simp only [reserved, upd2_apply] at *; grind)

/-- An emptied market is never recommended. -/
theorem emptied_is_never_recommended {s : State} {signer : Key} {m : Mint} {e : Nat} {r : Market}
    (h : s.market m e = some r) (gone : r.emptied = true) : step s (.recommendMarket signer m e) = none := by
  simp only [step, h]
  split
  next heq => cases heq; simp [gone]
  · rfl

/-! ### TH-8 -/

/-- A reservation after the first finds the market of the previous epoch resolved or emptied, or the head
    newer than the release of that market. Without such a market the previous curve still funds and its
    holders are bound to a release older than the head. -/
theorem th8_previous_market_done {s t : State} (h : Reachable s) {c : CurveId} {m : Mint} {e bound : Nat}
    (hs : step s (.reserveCurve c m (e + 1) bound) = some t) :
    (∃ r, s.market m e = some r ∧ (r.resolved = true ∨ r.releaseSeq < s.head ∨ r.emptied = true)) ∨ (Funding s m e ∧ 0 < bound ∧ bound < s.head) := by
  have i := (reachable_inv h).2 m
  simp only [step] at hs
  split at hs
  · contradiction
  split at hs
  · simp at hs
  next sl hsl =>
    have j := i.of_slot hsl
    split at hs
    next hc =>
      obtain ⟨-, he, hd⟩ := hc
      obtain rfl : e = sl.lastEpoch := by omega
      rcases hd with ⟨hf, hd⟩ | ⟨hf, hb⟩
      · have hl := j.lastFree hf
        simp only [lastMarketDone, hl] at hd
        split at hd
        · contradiction
        next r hr =>
          have := j.lastSeq _ r hl hr
          exact .inl ⟨r, hr, by simpa [this, or_assoc] using hd⟩
      · exact .inr ⟨⟨(j.opened _).2 (Nat.le_refl _), j.held (by simp [hf])⟩, hb⟩
    · contradiction

/-! ### TH-9 (Register part) and TH-10 -/

/-- An activation changes no slot, no market record and no reservation. -/
theorem th9_activation_touches_no_market {s t : State} {signer : Key} {q : Nat} (hs : step s (.activateRelease signer q) = some t) :
    t.slot = s.slot ∧ t.market = s.market ∧ t.opened = s.opened := by
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | (cases hs; exact ⟨rfl, rfl, rfl⟩)

/-- The head changes only when the operator activates the pending release after its notice, and it
    becomes that release, which is newer. -/
theorem th10_head_changes_only_by_activation {s t : State} (h : Reachable s) {i : Instr} (hs : step s i = some t)
    (hd : t.head ≠ s.head) :
    i = .activateRelease s.operator t.head ∧ s.pending = some t.head ∧ s.head < t.head ∧
      ∃ r, s.release t.head = some r ∧ r.eligibleAt ≤ s.now := by
  have g := (reachable_inv h).1.pending
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; grind [reserved])

/-- A graduation binds a release that was activated, so never a pending or cancelled one. Which one is
    the Curve's choice: the release its holders bought into (TH-32). -/
theorem th10_destination_was_activated {s t : State} (h : Reachable s) {c : CurveId} {m : Mint} {e q : Nat} {b : Bindings} {slotNow : Nat}
    (hs : step s (.commitGraduation c m e q b slotNow) = some t) :
    (∃ r, s.release q = some r ∧ r.status = .activated) ∧ 0 < q ∧ q ≤ s.head ∧ s.pending ≠ some q := by
  have g := (reachable_inv h).1.pending
  have a := (reachable_inv h).1.active q
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | grind

/-- Every release waits its notice: a record that a proposal creates is eligible `notice` seconds
    after the time of the proposal. -/
theorem th10_notice {s t : State} {signer : Key} {v : Nat} (hs : step s (.proposeRelease signer v) = some t) :
    t.head = s.head ∧ ∃ p r, t.pending = some p ∧ t.release p = some r ∧ r.eligibleAt = s.now + s.notice := by
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | (cases hs; grind [upd_apply])

/-- The eligibility time and the predecessor of a release never change, so the notice counted at the
    proposal is the one the activation has to wait for. -/
theorem th10_eligibility_is_fixed {s t : State} (h : Reachable s) {i : Instr} (hs : step s i = some t) {q : Nat} {r : Release}
    (hr : s.release q = some r) : ∃ r', t.release q = some r' ∧ r'.eligibleAt = r.eligibleAt ∧ r'.predecessor = r.predecessor := by
  have g := (reachable_inv h).1.fresh
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; simp only [reserved, upd_apply, cancelIn_apply] at *; grind)

/-- The graduation of an overtaken curve leaves the slot to the later epoch: its curve, its last
    market and the release of that market stay as they are. -/
theorem th3_overtaken_graduation_keeps_the_slot {s t : State} {c : CurveId} {m : Mint} {e q : Nat} {b : Bindings} {slotNow : Nat}
    (hs : step s (.commitGraduation c m e q b slotNow) = some t) {sl : Slot} (hsl : s.slot m = some sl) (hf : sl.funding ≠ some (m, e)) :
    t.slot m = some { sl with committed := sl.committed + 1 } := by
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | (cases hs; simp only [upd_apply] at *; grind)

/-! ### TH-12 -/

/-- The operator changes only when the proposed key itself accepts before the expiry; the head stays
    and no release proposal is left. -/
theorem th12_operator_changes_only_by_acceptance {s t : State} {i : Instr} (hs : step s i = some t) (ho : t.operator ≠ s.operator) :
    i = .acceptOperator t.operator ∧ (∃ expiry, s.proposal = some (t.operator, expiry) ∧ s.now < expiry) ∧
      t.head = s.head ∧ t.pending = none ∧ t.proposal = none := by
  cases i <;> simp only [step] at hs <;> (repeat' split at hs) <;>
    first
    | contradiction
    | (cases hs; grind [reserved])

/-- The acceptance leaves the record of the release that was pending in status cancelled. -/
theorem th12_acceptance_cancels_the_pending_release {s t : State} (h : Reachable s) {signer : Key}
    (hs : step s (.acceptOperator signer) = some t) {p : Nat} (hp : s.pending = some p) :
    (t.release p).map (·.status) = some .cancelled := by
  have g := (reachable_inv h).1.pending p hp
  simp only [step] at hs
  repeat' split at hs
  all_goals first
    | contradiction
    | (cases hs; cases hr : s.release p <;> simp_all [cancelIn_apply])

/-! ### Refusals that no reachable state produces. They justify the constructed cases of 1203 at
    activation, 1222 and 1271, and a market record behind every free slot (1270). -/

theorem pending_predecessor_is_head {s : State} (h : Reachable s) {p : Nat} (hp : s.pending = some p) :
    ∃ r, s.release p = some r ∧ r.status = .pending ∧ r.predecessor = s.head := by
  have g := (reachable_inv h).1.pending p hp
  cases hr : s.release p <;> simp_all

theorem held_slot_names_its_epoch_without_record {s : State} (h : Reachable s) {m : Mint} {sl : Slot} (hsl : s.slot m = some sl)
    {c : CurveId} (hc : sl.funding = some c) : c = (m, sl.lastEpoch) ∧ s.market m sl.lastEpoch = none := by
  have i := ((reachable_inv h).2 m).of_slot hsl
  have a := i.holder
  have b := i.held
  grind

theorem free_slot_has_a_last_market {s : State} (h : Reachable s) {m : Mint} {sl : Slot} (hsl : s.slot m = some sl)
    (hf : sl.funding = none) : ∃ r, sl.lastInstance = some sl.lastEpoch ∧ s.market m sl.lastEpoch = some r ∧ sl.lastReleaseSeq = r.releaseSeq := by
  have i := ((reachable_inv h).2 m).of_slot hsl
  have a := i.lastFree hf
  have b := i.lastExists sl.lastEpoch
  have c := i.lastSeq sl.lastEpoch
  cases hr : s.market m sl.lastEpoch <;> grind

/-! ### The model is not empty: a first market, its resolution, a second curve
    and a third one that overtakes it are reachable. -/

def exampleBindings : Bindings := ⟨1, 2, 3, 4, 5, 247⟩

def exampleRun : List Instr :=
  [.proposeRelease 9 0, .wait 60, .activateRelease 9 1, .reserveCurve (7, 0) 7 0 0, .commitGraduation (7, 0) 7 0 1 exampleBindings 100,
   .markResolved 7 0, .reserveCurve (7, 1) 7 1 0,
   .proposeRelease 9 1, .wait 60, .activateRelease 9 2, .reserveCurve (7, 2) 7 2 1]

def run (s : State) : List Instr → Option State
  | [] => some s
  | i :: rest => (step s i).bind fun t => run t rest

theorem run_reachable {s t : State} (h : Reachable s) (l : List Instr) (hr : run s l = some t) : Reachable t := by
  induction l generalizing s with
  | nil => simp only [run] at hr; cases hr; exact h
  | cons i rest ih =>
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    exact ih (.next i h hu) hr

theorem overtaken_curve_is_reachable : ∃ s, Reachable s ∧ Funding s 7 1 ∧ Funding s 7 2 ∧ s.market 7 0 ≠ none := by
  have h : ∃ t, run (start 0 9 60) exampleRun = some t ∧ t.opened 7 1 = true ∧ t.market 7 1 = none ∧
      t.opened 7 2 = true ∧ t.market 7 2 = none ∧ t.market 7 0 ≠ none := by
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨t, hr, a, b, c, d, e⟩ := h
  exact ⟨t, run_reachable (.start 0 9 60) _ hr, ⟨a, b⟩, ⟨c, d⟩, e⟩

end PerpUpG0004.RegisterModel
