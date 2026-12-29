-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.ExampleHistory
import LeanSVM.Verify.WitnessAuto
import PerpUpG0004.PriceSamples

/-!
# A refresh in a chain that the program reaches

The statements about a look ask for an accepted call in a reached chain. `refresh_met` proves that there is one: from a
chain in which the program owns nothing, the System program creates the price account, `Init` opens it, 6 slots and 3
seconds pass, and `Refresh` is accepted and is a sample. The kernel evaluates what the calls read and compute; that the
program accepts them is proved from that.
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ExampleHistory (applyFast apply_fast update committed_update stepped)

namespace PerpUpG0004.PriceReached
open PerpUpG0004.Price PerpUpG0004.PriceRuns PerpUpG0004.PriceStep PerpUpG0004.PriceSources PerpUpG0004.PriceLooks
open PerpUpG0004.PriceSamples

/-! ### Conditions that the kernel decides -/

/-- A declared account condition as a decision, for an owner that is free or the program. -/
def passes {n : Nat} (x : Inputs (Fin n)) (i : Fin n) (spec : AccountSpec (Fin n)) : Bool :=
  (!spec.writable || x.writable i) && (!spec.signer || x.signer i) &&
  (match spec.owner with
    | .any => true
    | .program => (x.acct i).owner == x.pid
    | _ => false) &&
  decide (spec.minSize ≤ UInt64.ofNat (x.acct i).data.size) &&
  (match spec.magic with
    | none => true
    | some (off, expected) => byteArrayReadU64 (x.acct i).data off.toNat == expected) &&
  (match spec.tag with
    | none => true
    | some (off, expected) => byteArrayReadU32 (x.acct i).data off.toNat == expected) &&
  decide ((x.acct i).lamports ≠ 0) &&
  (match spec.exactSize with
    | none => true
    | some size => UInt64.ofNat (x.acct i).data.size == size)

theorem sat_of {n : Nat} {x : Inputs (Fin n)} {i : Fin n} {spec : AccountSpec (Fin n)} (h : passes x i spec = true) :
    spec.Sat x i := by
  unfold passes at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨writable, signer⟩, owner⟩, least⟩, magic⟩, tag⟩, live⟩, size⟩ := h
  refine ⟨fun w => ?_, fun s => ?_, ?_, fun _ => least, fun off expected is => ?_, fun off expected is => ?_,
    fun _ => live, fun size_ is => ?_⟩
  · rcases writable with no | yes
    · rw [w] at no
      cases no
    · exact yes
  · rcases signer with no | yes
    · rw [s] at no
      cases no
    · exact yes
  · cases which : spec.owner with
    | any => trivial
    | program =>
      rw [which] at owner
      exact eq_of_beq owner
    | account _ =>
      rw [which] at owner
      cases owner
    | ownerOf _ =>
      rw [which] at owner
      cases owner
  · rw [is] at magic
    exact eq_of_beq magic
  · rw [is] at tag
    exact eq_of_beq tag
  · rw [is] at size
    exact eq_of_beq size

/-- The words that a handler writes for what it sees, or nothing if it refuses. -/
def written {n : Nat} {len : UInt64} {α β : Type} (H : Handler 1 (Fin n) len α β) (x : Inputs (Fin n)) (slot : UInt64) :
    Option Contract.Words :=
  match H.read.eval x with
  | .error _ => none
  | .ok v =>
    match (H.compute v slot).eval with
    | .error _ => none
    | .ok new => some (H.fields 0 v slot new).words

theorem reads_of {n : Nat} {len : UInt64} {α β : Type} {H : Handler 1 (Fin n) len α β} {x : Inputs (Fin n)}
    {slot : UInt64} (h : (written H x slot).isSome = true) :
    ∃ v new, H.read.eval x = .ok v ∧ (H.compute v slot).eval = .ok new := by
  unfold written at h
  split at h
  · cases h
  · next v read =>
    split at h
    · cases h
    · next new computed => exact ⟨v, new, read, computed⟩

theorem written_is {n : Nat} {len : UInt64} {α β : Type} {H : Handler 1 (Fin n) len α β} {x : Inputs (Fin n)}
    {slot : UInt64} {v : α} {new : β} (read : H.read.eval x = .ok v) (computed : (H.compute v slot).eval = .ok new) :
    written H x slot = some (H.fields 0 v slot new).words := by
  unfold written
  rw [read]
  dsimp only
  rw [computed]

/-! ### The accounts: 1,000 tokens with 9 decimals against 2,000 USDC -/

def key (i : UInt64) : Pubkey := ⟨i, 1, 2, 3⟩
def program : Pubkey := key 99
def price : Pubkey := key 1
def base : Pubkey := key 50
/-- An account for the shared place, which no venue read today uses. -/
def shared : Pubkey := key 90

def keyAt (off : UInt64) (k : Pubkey) : Contract.Words :=
  [(off, k.w0), (off + 8, k.w1), (off + 16, k.w2), (off + 24, k.w3)]

def account (k owner : Pubkey) (size : Nat) (words : Contract.Words) : ChainAcct :=
  { key := k, owner := owner, lamports := 1000000000, data := applyFast ⟨Array.replicate size 0⟩ words }

def others_ : List ChainAcct :=
  [account (key 10) Ids.RAYDIUM 752 ([(0, 6), (32, 9), (40, 6), (720, 4000)] ++ keyAt 336 (key 11) ++
      keyAt 368 (key 12) ++ keyAt 400 base ++ keyAt 432 Ids.USDC ++ keyAt 464 (key 13)),
    account (key 11) Ids.TOKEN 165 (keyAt 0 base ++ [(64, 1000000000000), (108, 1)]),
    account (key 12) Ids.TOKEN 165 (keyAt 0 Ids.USDC ++ [(64, 2000000000), (108, 1)]),
    account (key 13) Ids.TOKEN 82 [(36, 3000), (44, 0x109)],
    account base Ids.TOKEN 82 [(36, 5), (44, 0x109)],
    account shared systemProgId 0 []]

def blank : ChainAcct := account price program 304 []

/-- An address with lamports, of the System program. -/
def unowned : ChainAcct := account price systemProgId 0 []

/-- The program owns nothing yet. -/
def start : Chain := WitnessAuto.mkChain 100 (unowned :: others_) (unixTimestamp := 1000)
/-- The System program created the price account. -/
def made : Chain := update start [blank]

def dep : Deployment := .anyone program entry (fun _ => False) fun _ => False

/-! ### `Init` -/

def initMetas : List TxAccMeta :=
  [⟨price, true⟩, ⟨key 10, false⟩, ⟨key 11, false⟩, ⟨key 12, false⟩, ⟨key 13, false⟩, ⟨shared, false⟩, ⟨base, false⟩]
def initData_ : ByteArray :=
  ⟨([0, 0, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 0x0032009600010002 ++ u64ToLeBytes 0x01F4000500030002).toArray⟩

def init : Attempt entry 0 7 :=
  ExampleHistory.call entry program 0 7 made initMetas [price] initData_ (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem init_ok : init.ok := by
  refine Percolator.Declared.meets_timed init _ table init_row (init_safe _ _) (init_bounded _ _) (fun _ _ _ => rfl)
    (fun _ m => nomatch m) (by decide +kernel) ⟨rfl, by unfold Attempt.Distinct; decide +kernel, fun p listed => sat_of ?_, reads_of ?_⟩
    (by decide) unique
  · have all : ((initHandler 100 1000).specs.all fun p => passes init.inputs p.1 p.2) = true := by decide +kernel
    exact List.all_eq_true.mp all p listed
  · change (written (initHandler 100 1000) init.inputs 100).isSome = true
    decide +kernel

/-- The price account after `Init`. -/
def opened : ChainAcct :=
  { blank with data := applyFast blank.data ((written (initHandler 100 1000) init.inputs 100).getD []) }

/-- What an accepted call leaves, as what the handler writes. -/
theorem left {op : UInt8} {n : Nat} {len : UInt64} {α β : Type} {d : Attempt entry op (n + 1)}
    {H : Handler 1 (Fin (n + 1)) len α β} {v : α} {new : β} (a : Accepted d H v new) :
    d.committed.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with
      data := applyFast (d.c.acctOrEmpty (d.key 0)).data ((written H d.inputs d.c.slot).getD []) } := by
  rw [written_is a.read a.computed, Option.getD_some, ← apply_fast]
  exact a.data

theorem init_leaves : init.committed = update made [opened] := by
  obtain ⟨v, new, a⟩ := init_accepted init init_ok
  refine committed_update init_ok ?_ a.only (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨left a, nofun⟩

/-! ### `Refresh` -/

/-- 6 slots and 3 seconds later. -/
def later : Chain := { update made [opened] with slot := 106, unixTimestamp := 1003 }

def refreshMetas : List TxAccMeta :=
  [⟨price, true⟩, ⟨key 10, false⟩, ⟨key 11, false⟩, ⟨key 12, false⟩, ⟨key 13, false⟩, ⟨shared, false⟩]

def refresh : Attempt entry 2 6 :=
  ExampleHistory.call entry program 2 6 later refreshMetas [] ⟨#[2]⟩ (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem refresh_ok : refresh.ok := by
  refine Percolator.Declared.meets_timed refresh _ table refresh_row (refresh_safe _) (refresh_bounded _)
    (fun _ _ _ => rfl) (fun _ m => nomatch m) (by decide +kernel)
    ⟨rfl, by unfold Attempt.Distinct; decide +kernel, fun p listed => sat_of ?_, reads_of ?_⟩ (by decide) unique
  · have all : ((refreshHandler 1003).specs.all fun p => passes refresh.inputs p.1 p.2) = true := by decide +kernel
    exact List.all_eq_true.mp all p listed
  · change (written (refreshHandler 1003) refresh.inputs 106).isSome = true
    decide +kernel

/-! ### The history -/

theorem starts_new : StartsNew program start := by
  have all : ∀ a ∈ unowned :: others_, a.owner ≠ program ∧ a.lamports ≠ 0 := by decide +kernel
  have found {k : Pubkey} {a : ChainAcct} (get : start.accts k = some a) : a ∈ unowned :: others_ := by
    have get : (unowned :: others_).find? (fun a => a.key == k) = some a := get
    exact List.mem_of_find?_eq_some get
  refine ⟨fun k => ?_, fun k a get => (all a (found get)).2⟩
  cases get : start.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, get]
    decide
  | some a =>
    simp only [Chain.acctOrEmpty, get]
    exact (all a (found get)).1

theorem created : EntryStep dep start (.other systemProgId) made := by
  have zero : ((List.range 304).all fun i => byteArrayRead blank.data i == 0) = true := by decide +kernel
  have size : blank.data.size = 304 := by decide +kernel
  have empty : ∀ i, byteArrayRead blank.data i = 0 := PriceHistory.read8_zero fun j small => by
    rw [size] at small
    exact eq_of_beq (List.all_eq_true.mp zero j (List.mem_range.mpr small))
  exact ExampleHistory.other (a := blank) (old := unowned) (by decide) (by decide) rfl rfl fun _ => empty

/-- **The premises of the statements about a refresh hold together**: a pool was bound by an accepted `Init` in a reached
chain, and later in the same history an accepted `Refresh` of the same price account is a sample. -/
theorem refresh_met : ∃ (dep : Deployment) (d : Attempt entry 0 7) (d' : Attempt entry 2 6), d.ok ∧ d'.ok ∧
    Later dep d d' ∧ d'.key 0 = d.key 0 ∧ Reached entry dep d'.c ∧ d'.pid = dep.progId ∧
    Rested (before d') d'.c.slot d'.c.unixTimestamp := by
  have one : Reached entry dep init.c := ⟨rfl, by decide, start, _, starts_new, .entry created (.nil _)⟩
  have opens : Stepped dep init := stepped init rfl init_ok rfl fun _ _ => .inl ⟨trivial, id⟩
  have looks : Stepped dep refresh := stepped refresh rfl refresh_ok rfl fun _ _ => .inl ⟨trivial, id⟩
  have path : HistoryPath (EntryStep dep) init.committed [] refresh.c := by
    rw [init_leaves]
    change HistoryPath (EntryStep dep) (update made [opened]) [] later
    exact .time (c' := later) (by decide) rfl (.nil _)
  refine ⟨dep, init, refresh, init_ok, refresh_ok, ⟨one, opens, looks, _, path⟩, by decide +kernel,
    (one.later (.entry opens.2 (.nil _))).later path, by decide +kernel, ?_⟩
  unfold Rested
  change (106 : UInt64).toNat ≤ _ ∧ _ ≤ (106 : UInt64).toNat ∧ _ ≤ (1003 : UInt64).toNat
  decide +kernel

end PerpUpG0004.PriceReached
