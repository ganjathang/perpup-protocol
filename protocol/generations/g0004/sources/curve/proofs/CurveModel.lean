/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Transition model of one curve (INTERFACE.md sections 5.2 and 7) and the Curve theorems of
  section 17: TH-4, 5, 7, 11, 13, 27, 30, 31, 32 and the Curve part of TH-9, and TH-33 about the money in the fee escrow.

  The theorems speak about this model. Nothing here shows that a compiled program implements it.

  Modelling choices
  * One step is one successful instruction of the Curve, or anything others do in between
    (`outside`). A failed instruction changes nothing. The model is meant to accept every step the
    program accepts; that is an argument from the list below, not a theorem.
  * Amounts are natural numbers without an upper bound. The program keeps held counters and payments
    in 64 bits and refuses an overflow (1190). It raises the five lifetime counters modulo 2^64, so
    a stored one is the counter of the model modulo 2^64. `entries`, `partsPaid`, `feesLost` and `extraPaid` are
    counted here only, so that every unit has a place; the program does not store them. No condition and no payment
    reads any of these: `th11_lifetime_counters_decide_nothing`.
  * `outside` covers everybody else and the Token program: time passes, escrows may receive tokens,
    the vault may hold anything. Before a handover others can only burn shares, because the curve is
    the mint authority. Afterwards supply and authority are free, because the pool has the authority.
  * Share accounts, quote accounts and keys are numbered. `held` is the balance of one share account,
    `quoteHeld` that of one quote account of a user; the escrows, the vault and the treasury are
    fields of their own. A person may use any number of accounts.
  * The Curve lets the Token program decide who may burn. `MayBurn` is that rule: the signer is the
    delegate of the account and the approved amount is enough, or it is not the delegate and owns
    the account. Who approves a delegate is the owner's business outside the Curve.
  * Nobody but the curve can take tokens out of an escrow, and the balances of different share
    accounts together never exceed the supply. Both are properties of the Token program and
    assumptions here.
  * `head` is the newest activated release and `bound` the one the holders bought into; 0 means none.
    Only the order of releases counts, so the head at the opening has the number 1. `destination` is
    the release of the handover. `overtaken` says that a later epoch of the mint holds the slot.
    Others may raise the head at any time, and may overtake a curve bound to an older release.
  * `shareMint` is the index in the address of the share mint whose key the curve stores.
  * A closed account is one with nothing in it.

  Conditions of the program that the model leaves out: signatures other than a seller's, that the
  payer of a purchase has the money (its balance is lowered down to zero at most), account lists, addresses, data
  lengths, the least shares and the least payment of the user, funding of new accounts, the signed terms of a purchase, and at a handover
  the config, the record of the bound release, interfaces, pool address, receivers, evidence and preState. The answers of
  Verifier and Register at the finalisation are not modelled: a step may assume that they accept.
-/

namespace PerpUpG0004.CurveModel

def bps : Nat := 10000
def bufferBps : Nat := 80
def quoteMult : Nat := 9
def sharesMult : Nat := 2000
def protocolParts : Nat := 5
/-- The shares for one atom in a fair launch. -/
def fairShares : Nat := 200
def potCapBps : Nat := 2000

inductive Phase | opened | frozen | handover | graduated
  deriving DecidableEq

inductive Authority | curve | pool | other
  deriving DecidableEq

structure State where
  now : Int
  phase : Phase
  reopened : Bool
  target : Nat
  feeBps : Nat
  virtualQuote : Nat
  virtualShares : Nat
  reserve : Nat
  shareMint : Nat
  openedAt : Int
  frozenAt : Int
  feeAccrued : Nat
  ownerlessAccrued : Nat
  buffer : Nat
  pot : Nat
  poolPart : Nat
  protocol : Nat
  carry : Nat
  ownerlessHeld : Nat
  paidFees : Nat
  paidOwnerless : Nat
  paidDonations : Nat
  entries : Nat
  partsPaid : Nat
  feesLost : Nat
  extraPaid : Nat
  capitalPaid : Nat
  bufferPaid : Nat
  vaultBefore : Nat
  supplyAtHandover : Nat
  escrowAfter : Nat
  supply : Nat
  authority : Authority
  escrow : Nat
  feeEscrow : Nat
  vault : Nat
  treasury : Nat
  held : Nat → Nat
  owner : Nat → Nat
  delegate : Nat → Option Nat
  allowance : Nat → Nat
  quoteHeld : Nat → Nat
  head : Nat
  bound : Nat
  overtaken : Bool
  destination : Nat
  /-- Kind of the curve: a fair launch, or the bonding curve. No instruction changes it. -/
  fair : Bool

/-- The buffer that belongs to a reserve. -/
def bufferFor (reserve : Nat) : Nat := reserve * bufferBps / bps
def bufferDue (s : State) : Nat := bufferFor s.target

/-- What stays in the fee escrow when the treasury sweeps it: buffer, pot and the part of the pool. -/
def feesKept (s : State) : Nat := s.buffer + s.pot + s.poolPart
/-- Everything the fee escrow holds for somebody. The carry is no money. -/
def feesOwed (s : State) : Nat := feesKept s + s.protocol + s.ownerlessHeld
/-- The shares that the curve has issued and not taken back; never less than the supply. -/
def issued (s : State) : Nat := sharesMult * s.target - s.virtualShares
/-- The most the pot may hold for `shares` issued shares. -/
def potCap (shares : Nat) : Nat := shares * (quoteMult * potCapBps) / (sharesMult * bps)

/-- `ceil(a / b)` as the program computes it. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

/-- Every group of different share accounts has at most the supply. -/
def Balanced (s : State) : Prop := ∀ l : List Nat, l.Nodup → (l.map s.held).sum ≤ s.supply

/-- The Token program lets `signer` burn `shares` of this account. -/
def MayBurn (s : State) (signer account shares : Nat) : Prop :=
  (s.delegate account = some signer ∧ shares ≤ s.allowance account) ∨
  (s.delegate account ≠ some signer ∧ s.owner account = signer)

/-! ### Amounts (sections 7.2 and 7.3) -/

/-! A fee without its part for the buffer: a fifth to the protocol, with the carry of the last division, the rest to the pot. -/
def protocolShare (s : State) (amount : Nat) : Nat := (s.carry + amount) / protocolParts
def potShare (s : State) (amount : Nat) : Nat := amount - protocolShare s amount
def nextCarry (s : State) (amount : Nat) : Nat := (s.carry + amount) % protocolParts

def buyNet (s : State) (wanted : Nat) : Nat := min wanted (s.target - s.reserve)
def buyFee (s : State) (net : Nat) : Nat := ceilDiv (net * s.feeBps) bps
def buyShares (s : State) (net : Nat) : Nat :=
  if s.fair then net * fairShares else net * s.virtualShares / (s.virtualQuote + net)
/-- What the buyer pays into the pot for the part of it that the new shares get. -/
def buyEntry (s : State) (net : Nat) : Nat :=
  if issued s = 0 then 0 else ceilDiv (s.pot * buyShares s net) (issued s)
def buyCost (s : State) (net : Nat) : Nat := net + buyFee s net + buyEntry s net
/-- The part of the fee that fills the buffer. -/
def buyBuffer (s : State) (net : Nat) : Nat := min (buyFee s net) (bufferFor (s.reserve + net) - s.buffer)
/-- The pot after a purchase, before the cap. -/
def buyPot (s : State) (net : Nat) : Nat := s.pot + buyEntry s net + potShare s (buyFee s net - buyBuffer s net)
def buyCap (s : State) (net : Nat) : Nat :=
  if s.fair then 0 else potCap (sharesMult * s.target - (s.virtualShares - buyShares s net))

def saleOut (s : State) (shares : Nat) : Nat :=
  if shares = s.supply then s.reserve
  else if s.fair then shares / fairShares else shares * s.virtualQuote / (s.virtualShares + shares)
def saleFee (s : State) (out : Nat) : Nat :=
  if out = 0 then 0 else min (ceilDiv (out * s.feeBps) bps) (out - 1)
/-- The pot that a sale is paid from, with the pot's share of its own fee. -/
def salePot (s : State) (shares : Nat) : Nat := s.pot + potShare s (saleFee s (saleOut s shares))
/-- The seller's part of it: all of it for the last shares. -/
def salePart (s : State) (shares : Nat) : Nat :=
  if s.fair then 0 else if shares = s.supply then salePot s shares else salePot s shares * shares / issued s
/-- All that a seller receives. -/
def saleTotal (s : State) (shares : Nat) : Nat := saleOut s shares - saleFee s (saleOut s shares) + salePart s shares
def saleCap (s : State) (shares : Nat) : Nat :=
  if s.fair then 0 else potCap (sharesMult * s.target - (s.virtualShares + shares))

/-- What an overtaken curve without holders gives up: it never starts again. -/
def leftBehind (s : State) : Nat := if s.overtaken then s.buffer + s.poolPart else 0

/-- The most that the fees add to the capital: all of them behind a bonding curve, the fee rate of the target after a
    fair launch. -/
def capitalLimit (s : State) : Nat := if s.fair then s.target * s.feeBps / bps else s.pot + s.poolPart

/-- What pot and part of the pool add to the capital of the market, which never exceeds the supply. -/
def extraCapital (s : State) : Nat := min (min (s.pot + s.poolPart) (capitalLimit s)) (s.supply - s.target)

/-! ### Instructions -/

/-- The opening price path without a reserve, bound to no release. -/
def restart (s : State) : State :=
  { s with phase := .opened, reopened := false, virtualQuote := quoteMult * s.target,
           virtualShares := sharesMult * s.target, reserve := 0, frozenAt := 0, bound := 0 }

/-- The quote account `payer` pays, the share account `who` receives. The first purchase of an empty
    curve binds it to the head. -/
def bought (s : State) (payer who net : Nat) : State :=
  let fills := s.reserve + net = s.target ∧ s.reopened = false
  { s with
    reserve := s.reserve + net, virtualQuote := s.virtualQuote + net,
    virtualShares := s.virtualShares - buyShares s net, supply := s.supply + buyShares s net,
    escrow := s.escrow + net, feeEscrow := s.feeEscrow + (buyFee s net + buyEntry s net),
    feeAccrued := s.feeAccrued + buyFee s net, entries := s.entries + buyEntry s net,
    buffer := s.buffer + buyBuffer s net,
    protocol := s.protocol + protocolShare s (buyFee s net - buyBuffer s net),
    carry := nextCarry s (buyFee s net - buyBuffer s net),
    pot := min (buyPot s net) (buyCap s net), poolPart := s.poolPart + (buyPot s net - buyCap s net),
    phase := if fills then .frozen else s.phase, frozenAt := if fills then s.now else s.frozenAt,
    held := upd s.held who (s.held who + buyShares s net),
    quoteHeld := upd s.quoteHeld payer (s.quoteHeld payer - buyCost s net),
    bound := if s.supply = 0 then s.head else s.bound }

/-- `signer` sells shares of the account `who`; the quote account `dest` receives the payment out of both escrows. A
    delegate uses up its approval. The pot is capped only for the shares that stay. The sale of the last shares also
    writes the opening price path and `reopened`, ends the binding, and leaves buffer and part of the pool to the next
    holders, or to nobody if a later epoch took the place of this curve. -/
def sold (s : State) (signer who dest shares : Nat) : State :=
  let out := saleOut s shares
  let fee := saleFee s out
  let rest := salePot s shares - salePart s shares
  let gone := if shares = s.supply ∧ s.overtaken = true then s.buffer + s.poolPart + rest else 0
  { s with
    reserve := s.reserve - out, supply := s.supply - shares,
    virtualQuote := if shares = s.supply then quoteMult * s.target else s.virtualQuote - out,
    virtualShares := if shares = s.supply then sharesMult * s.target else s.virtualShares + shares,
    reopened := if shares = s.supply then false else s.reopened,
    escrow := s.escrow - out, feeEscrow := s.feeEscrow + fee - salePart s shares,
    feeAccrued := s.feeAccrued + fee, partsPaid := s.partsPaid + salePart s shares,
    protocol := s.protocol + protocolShare s fee, carry := nextCarry s fee,
    pot := if shares = s.supply then 0 else min rest (saleCap s shares),
    poolPart := if shares = s.supply then (if s.overtaken then 0 else s.poolPart + rest)
      else s.poolPart + (rest - saleCap s shares),
    buffer := if shares = s.supply ∧ s.overtaken = true then 0 else s.buffer,
    ownerlessHeld := s.ownerlessHeld + gone,
    ownerlessAccrued := s.ownerlessAccrued + gone,
    feesLost := s.feesLost + gone,
    held := upd s.held who (s.held who - shares),
    quoteHeld := upd s.quoteHeld dest (s.quoteHeld dest + saleTotal s shares),
    allowance := if s.delegate who = some signer then upd s.allowance who (s.allowance who - shares) else s.allowance,
    delegate := if s.delegate who = some signer ∧ s.allowance who = shares then upd s.delegate who none else s.delegate,
    bound := if shares = s.supply then 0 else s.bound }

def reopenedState (s : State) : State :=
  { s with phase := .opened, reopened := true, frozenAt := 0 }

/-- Without holders reserve and pot belong to nobody. -/
def recovered (s : State) : State :=
  { restart s with
    escrow := s.escrow - s.reserve, feeEscrow := s.feeEscrow + s.reserve,
    pot := 0, buffer := if s.overtaken then 0 else s.buffer, poolPart := if s.overtaken then 0 else s.poolPart,
    feesLost := s.feesLost + (s.pot + leftBehind s),
    ownerlessAccrued := s.ownerlessAccrued + (s.reserve + s.pot + leftBehind s),
    ownerlessHeld := s.ownerlessHeld + (s.reserve + s.pot + leftBehind s) }

def swept (s : State) : State :=
  { s with
    escrow := s.reserve, feeEscrow := feesKept s, protocol := 0, ownerlessHeld := 0,
    paidFees := s.paidFees + s.protocol, paidOwnerless := s.paidOwnerless + s.ownerlessHeld,
    paidDonations := s.paidDonations + (s.escrow - s.reserve) + (s.feeEscrow - feesOwed s),
    treasury := s.treasury + (s.escrow - s.reserve) + (s.feeEscrow - feesKept s) }

/-- The reserve and all that waits for the pool leave for the two receivers. -/
def handedOver (s : State) : State :=
  { s with
    phase := .handover, escrowAfter := s.escrow - s.reserve, escrow := s.escrow - s.reserve,
    feeEscrow := s.feeEscrow - feesKept s, buffer := 0, pot := 0, poolPart := 0,
    extraPaid := extraCapital s, capitalPaid := s.reserve + extraCapital s, bufferPaid := feesKept s - extraCapital s,
    vaultBefore := s.vault, supplyAtHandover := s.supply, authority := .pool, destination := s.bound }

def finalized (s : State) : State := { s with phase := .graduated, reserve := 0 }

/-- What others can change. -/
structure Outside (s t : State) : Prop where
  same : t = { s with now := t.now, escrow := t.escrow, feeEscrow := t.feeEscrow, vault := t.vault,
                      supply := t.supply, authority := t.authority, held := t.held,
                      owner := t.owner, delegate := t.delegate, allowance := t.allowance, quoteHeld := t.quoteHeld,
                      head := t.head, overtaken := t.overtaken }
  escrow : s.escrow ≤ t.escrow
  feeEscrow : s.feeEscrow ≤ t.feeEscrow
  before : s.phase = .opened ∨ s.phase = .frozen → t.supply ≤ s.supply ∧ t.authority = s.authority
  balanced : Balanced t
  head : s.head ≤ t.head
  overtaken : t.overtaken ≠ s.overtaken → t.overtaken = true ∧ 0 < s.bound ∧ s.bound < t.head

/-- The conditions of a purchase of `wanted`, of which the curve takes what it still needs, for at most `spend` in total. -/
structure CanBuy (s : State) (wanted spend : Nat) : Prop where
  phase : s.phase = .opened
  room : s.reserve < s.target
  holders : 0 < s.supply ∨ s.reserve = 0
  net : 0 < buyNet s wanted
  minted : 0 < buyShares s (buyNet s wanted)
  left : buyShares s (buyNet s wanted) < s.virtualShares
  cost : buyCost s (buyNet s wanted) ≤ spend
  backed : s.reserve ≤ s.escrow
  current : 0 < s.supply ∨ s.overtaken = false

/-- One successful instruction of the Curve except the finalisation, or something outside. -/
inductive Step : State → State → Prop
  | buy (s : State) (payer who wanted spend : Nat) : CanBuy s wanted spend → Step s (bought s payer who (buyNet s wanted))
  | sell (s : State) (signer who dest shares : Nat) : s.phase = .opened → 0 < shares → shares ≤ s.supply →
      shares ≤ s.held who → MayBurn s signer who shares → saleOut s shares ≤ s.reserve → s.reserve ≤ s.escrow →
      Step s (sold s signer who dest shares)
  | reopen (s : State) : s.phase = .frozen → s.now - s.frozenAt ≥ 600 → Step s (reopenedState s)
  | recovery (s : State) : s.phase = .opened → s.supply = 0 → s.reserve ≤ s.escrow → Step s (recovered s)
  | sweep (s : State) : s.phase ≠ .handover → s.reserve ≤ s.escrow → feesOwed s ≤ s.feeEscrow →
      Step s (swept s)
  | handover (s : State) : s.phase = .opened ∨ s.phase = .frozen → s.reserve = s.target → s.target ≤ s.supply →
      s.reserve ≤ s.escrow → bufferDue s ≤ s.buffer → feesKept s ≤ s.feeEscrow → Step s (handedOver s)
  | outside (s t : State) : Outside s t → Step s t

/-- FinalizeHandoverV1 with the Curve's own checks on money and shares. -/
structure CanFinalize (s : State) : Prop where
  phase : s.phase = .handover
  escrow : s.escrow = s.escrowAfter
  vault : s.vault = s.vaultBefore + (s.capitalPaid + s.bufferPaid)
  supply : s.supply = s.supplyAtHandover
  authority : s.authority = .pool

/-! ### Transactions -/

/-- A top-level instruction as this curve sees it: its own finalisation, or anything else, which may
    reach the Curve through calls. -/
inductive Top | finalize | other
  deriving DecidableEq

/-- What happens to the curve inside a top-level instruction that is followed by `rest`. A handover
    demands that exactly the finalisation follows (1113, 1115). -/
inductive Inside (rest : List Top) : State → State → Prop
  | done (s : State) : Inside rest s s
  | step (s t u : State) : Step s t → (t.phase = .handover → s.phase = .handover ∨ rest = [.finalize]) →
      Inside rest t u → Inside rest s u

/-- A successful transaction. If any instruction fails, nothing of it remains. -/
inductive Run : List Top → State → State → Prop
  | done (s : State) : Run [] s s
  | other (rest : List Top) (s t u : State) : Inside rest s t → Run rest t u → Run (.other :: rest) s u
  | finalize (s u : State) : CanFinalize s → Run [] (finalized s) u → Run [.finalize] s u

/-- The state after `Open`. -/
def start (now : Int) (target feeBps : Nat) (fair : Bool) : State where
  now := now
  phase := .opened
  reopened := false
  target := target
  feeBps := feeBps
  virtualQuote := quoteMult * target
  virtualShares := sharesMult * target
  reserve := 0
  shareMint := 0
  openedAt := now
  frozenAt := 0
  feeAccrued := 0
  ownerlessAccrued := 0
  buffer := 0
  pot := 0
  poolPart := 0
  protocol := 0
  carry := 0
  ownerlessHeld := 0
  paidFees := 0
  paidOwnerless := 0
  paidDonations := 0
  entries := 0
  partsPaid := 0
  feesLost := 0
  extraPaid := 0
  capitalPaid := 0
  bufferPaid := 0
  vaultBefore := 0
  supplyAtHandover := 0
  escrowAfter := 0
  supply := 0
  authority := .curve
  escrow := 0
  feeEscrow := 0
  vault := 0
  treasury := 0
  held := fun _ => 0
  owner := fun _ => 0
  delegate := fun _ => none
  allowance := fun _ => 0
  quoteHeld := fun _ => 0
  head := 1
  bound := 0
  overtaken := false
  destination := 0
  fair := fair

/-- States between two instructions, also inside a transaction. -/
inductive Reachable (target feeBps : Nat) : State → Prop
  | start (now : Int) (fair : Bool) : Reachable target feeBps (start now target feeBps fair)
  | step (s t : State) : Reachable target feeBps s → Step s t → Reachable target feeBps t
  | finalize (s : State) : Reachable target feeBps s → CanFinalize s → Reachable target feeBps (finalized s)

/-- The settings an opening accepts (1165). -/
structure ValidTerms (target feeBps : Nat) : Prop where
  target : 2000000 ≤ target
  fee : 80 ≤ feeBps ∧ feeBps ≤ 9999

/-! ### Arithmetic -/

theorem ceilDiv_ge (a b : Nat) (h : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have := Nat.div_add_mod (a + b - 1) b
  have := Nat.mod_lt (a + b - 1) h
  rw [Nat.mul_comm]
  omega

theorem ceilDiv_le (a b c : Nat) (h : 0 < b) (hc : a ≤ c * b) : ceilDiv a b ≤ c := by
  unfold ceilDiv
  have : a + b - 1 < (c + 1) * b := by rw [Nat.add_mul]; omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h).mpr this)

/-- The product of the price path does not fall when `x` of `b` leaves for `n` more of `a`. -/
theorem product_grows (a b n : Nat) : a * b ≤ (a + n) * (b - n * b / (a + n)) := by
  have h1 : n * b / (a + n) * (a + n) ≤ n * b := Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.add_mul]
  rw [Nat.mul_comm] at h1
  omega

theorem share_of_reserve (n a b : Nat) (h : n ≤ b) : n * a / b ≤ a := by
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right a h

theorem sum_upd_other (f : Nat → Nat) (w v : Nat) (l : List Nat) (h : w ∉ l) :
    (l.map (upd f w v)).sum = (l.map f).sum := by
  congr 1
  apply List.map_congr_left
  intro k hk
  have : k ≠ w := fun e => h (e ▸ hk)
  simp [upd, this]

theorem sum_upd_mem (f : Nat → Nat) (w v : Nat) (l : List Nat) (hl : l.Nodup) (h : w ∈ l) :
    (l.map (upd f w v)).sum + f w = (l.map f).sum + v := by
  induction l with
  | nil => simp at h
  | cons k rest ih =>
    obtain ⟨hk, hr⟩ := List.nodup_cons.mp hl
    by_cases e : k = w
    · subst e
      simp only [List.map_cons, List.sum_cons, sum_upd_other f k v rest hk, upd, ite_true]
      omega
    · have hm : w ∈ rest := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      have := ih hr hm
      have hf : upd f w v k = f k := by simp [upd, e]
      simp only [List.map_cons, List.sum_cons, hf]
      omega

/-! ### Invariants -/

/-- The ledger in every phase. Every fee and every entry is in one counter of the curve or was paid. -/
structure Ledger (s : State) : Prop where
  fees : s.feeAccrued + s.entries = feesKept s + s.protocol + s.paidFees + s.partsPaid + s.feesLost + s.extraPaid + s.bufferPaid
  ownerless : s.ownerlessAccrued = s.ownerlessHeld + s.paidOwnerless
  carry : s.carry < protocolParts
  feeEscrow : feesOwed s ≤ s.feeEscrow
  trading : s.phase = .opened ∨ s.phase = .frozen → s.reserve ≤ s.escrow ∧ s.bufferPaid = 0 ∧ s.extraPaid = 0
  transit : s.phase = .handover → s.escrowAfter ≤ s.escrow ∧ s.reserve = s.target
  left : s.phase = .handover ∨ s.phase = .graduated → bufferDue s ≤ s.bufferPaid ∧ feesKept s = 0 ∧
    s.capitalPaid = s.target + s.extraPaid ∧ s.capitalPaid ≤ s.supplyAtHandover
  graduated : s.phase = .graduated → s.reserve = 0

/-- The price path while the curve trades. The product of both virtual amounts never falls below its
    opening value: purchases and all other sales round in its favour, burns outside the Curve do not
    touch it, and the sale of the last shares and the recovery reset write the opening path. -/
structure Price (s : State) : Prop where
  quote : s.virtualQuote = quoteMult * s.target + s.reserve
  shares : 0 < s.virtualShares
  total : s.virtualShares + s.supply ≤ sharesMult * s.target
  product : s.fair = false → quoteMult * s.target * (sharesMult * s.target) ≤ s.virtualQuote * s.virtualShares
  /-- A fair launch has issued at most two hundred shares for an atom of the reserve. -/
  issued : s.fair = true → sharesMult * s.target ≤ s.virtualShares + fairShares * s.reserve
  reserve : s.reserve ≤ s.target

structure Inv (target feeBps : Nat) (s : State) : Prop where
  target : s.target = target
  fee : s.feeBps = feeBps
  ledger : Ledger s
  price : s.phase = .opened ∨ s.phase = .frozen → Price s
  buffer : s.phase = .opened ∨ s.phase = .frozen → bufferFor s.reserve ≤ s.buffer
  cap : s.phase = .opened ∨ s.phase = .frozen → s.pot ≤ potCap (issued s)
  frozen : s.phase = .frozen → s.reserve = s.target
  thawed : s.phase = .opened → s.frozenAt = 0
  balanced : Balanced s
  mint : s.shareMint = 0
  /-- A fair launch has no pot. -/
  flat : s.fair = true → s.pot = 0

theorem potShare_le (s : State) (a : Nat) (h : s.carry < protocolParts) : protocolShare s a + potShare s a = a := by
  unfold potShare protocolShare protocolParts at *
  omega

theorem nextCarry_lt (s : State) (a : Nat) : nextCarry s a < protocolParts := Nat.mod_lt _ (by decide)

/-- No sale takes more out of the pot than it holds. -/
theorem salePart_le (s : State) (n : Nat) (h : n ≤ issued s) : salePart s n ≤ salePot s n := by
  unfold salePart; split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  · rw [Nat.mul_comm]; exact share_of_reserve n _ _ h

theorem supply_issued {s : State} (h : Price s) : s.supply ≤ issued s := by
  have := h.total; unfold issued; omega

theorem extraCapital_le (s : State) : extraCapital s ≤ s.pot + s.poolPart ∧ extraCapital s ≤ s.supply - s.target := by
  unfold extraCapital; omega

/-! ### Every step preserves the invariants -/

theorem ledger_buy {s : State} (h : Ledger s) (payer who n : Nat) (ho : s.phase = .opened) : Ledger (bought s payer who n) := by
  have ht := h.trading (.inl ho)
  have h1 := h.fees; have h2 := h.feeEscrow
  have h3 := potShare_le s (buyFee s n - buyBuffer s n) h.carry
  have h4 : buyBuffer s n ≤ buyFee s n := Nat.min_le_left _ _
  have hp : (bought s payer who n).phase = .opened ∨ (bought s payer who n).phase = .frozen := by
    simp only [bought]; split <;> simp [ho]
  unfold feesOwed feesKept at *
  constructor
  · simp only [bought, feesKept, buyPot]; omega
  · exact h.ownerless
  · exact nextCarry_lt _ _
  · simp only [bought, feesOwed, feesKept, buyPot]; omega
  · intro _; simp only [bought]; omega
  · intro hq; rw [hq] at hp; simp at hp
  · intro hq; rcases hq with hq | hq <;> (rw [hq] at hp; simp at hp)
  · intro hq; rw [hq] at hp; simp at hp

theorem saleFee_le (s : State) (out : Nat) : saleFee s out ≤ out := by
  unfold saleFee; split <;> omega

theorem ledger_sell {s : State} (h : Ledger s) (signer who dest n : Nat) (ho : s.phase = .opened) (hn : n ≤ issued s) :
    Ledger (sold s signer who dest n) := by
  have ht := h.trading (.inl ho)
  have h1 := h.fees; have h2 := h.feeEscrow; have h0 := h.ownerless
  have h3 := potShare_le s (saleFee s (saleOut s n)) h.carry
  have h4 := salePart_le s n hn
  have sum : (sold s signer who dest n).buffer + (sold s signer who dest n).pot + (sold s signer who dest n).poolPart
      + (if n = s.supply ∧ s.overtaken = true then s.buffer + s.poolPart + (salePot s n - salePart s n) else 0)
      = s.buffer + s.poolPart + (salePot s n - salePart s n) := by
    simp only [sold]
    by_cases e : n = s.supply
    · cases s.overtaken <;> simp [e] <;> omega
    · simp only [e, false_and, ite_false]; omega
  unfold feesOwed feesKept at *
  unfold salePot at h4 sum
  constructor
  · simp only [sold, feesKept, salePot] at sum ⊢
    omega
  · simp only [sold]; omega
  · exact nextCarry_lt _ _
  · simp only [sold, feesOwed, feesKept, salePot] at sum ⊢
    omega
  · intro _; simp only [sold]; omega
  · intro hq; simp [sold, ho] at hq
  · intro hq; simp [sold, ho] at hq
  · intro hq; simp [sold, ho] at hq

theorem ledger_reopen {s : State} (h : Ledger s) (hf : s.phase = .frozen) : Ledger (reopenedState s) :=
  ⟨h.fees, h.ownerless, h.carry, h.feeEscrow, fun _ => h.trading (.inr hf), by simp [reopenedState], by simp [reopenedState],
    by simp [reopenedState]⟩

theorem ledger_recovery {s : State} (h : Ledger s) (ho : s.phase = .opened) : Ledger (recovered s) := by
  have ht := h.trading (.inl ho)
  have h1 := h.fees; have h2 := h.feeEscrow; have h3 := h.ownerless
  unfold feesOwed feesKept at *
  refine ⟨?_, ?_, h.carry, ?_, fun _ => ⟨Nat.zero_le _, ht.2⟩, by simp [recovered, restart], by simp [recovered, restart],
    by simp [recovered, restart]⟩
  · simp only [recovered, restart, feesKept, leftBehind]
    cases s.overtaken <;> simp only [ite_true, ite_false, reduceCtorEq] <;> omega
  · simp only [recovered, restart]; omega
  · simp only [recovered, restart, feesOwed, feesKept, leftBehind]
    cases s.overtaken <;> simp only [ite_true, ite_false, reduceCtorEq] <;> omega

theorem ledger_sweep {s : State} (h : Ledger s) (hp : s.phase ≠ .handover) : Ledger (swept s) := by
  have h1 := h.fees; have h2 := h.ownerless
  refine ⟨?_, ?_, h.carry, ?_, fun ht => ⟨Nat.le_refl _, (h.trading ht).2⟩, fun hq => absurd hq hp, h.left, h.graduated⟩
  · simp only [swept, feesKept] at h1 ⊢; omega
  · simp only [swept]; omega
  · simp only [swept, feesOwed, feesKept]; omega

theorem ledger_handover {s : State} (h : Ledger s) (hp : s.phase = .opened ∨ s.phase = .frozen)
    (hf : s.reserve = s.target) (hs : s.target ≤ s.supply) (hd : bufferDue s ≤ s.buffer) : Ledger (handedOver s) := by
  have h1 := h.fees; have h2 := h.feeEscrow; have h3 := (h.trading hp).2
  have h4 := extraCapital_le s
  unfold feesOwed feesKept at *
  refine ⟨?_, h.ownerless, h.carry, ?_, by simp [handedOver], fun _ => ⟨Nat.le_refl _, hf⟩, fun _ => ⟨?_, rfl, ?_, ?_⟩, by simp [handedOver]⟩
  · simp only [handedOver, feesKept]; omega
  · simp only [handedOver, feesOwed, feesKept]; omega
  · show bufferDue s ≤ s.buffer + s.pot + s.poolPart - extraCapital s
    omega
  · simp only [handedOver]; omega
  · simp only [handedOver]; omega

theorem ledger_outside {s t : State} (h : Ledger s) (o : Outside s t) : Ledger t := by
  obtain ⟨same, he, hfe, -, -, -, -⟩ := o
  rw [same]
  exact ⟨h.fees, h.ownerless, h.carry, Nat.le_trans h.feeEscrow hfe, fun hp => ⟨Nat.le_trans (h.trading hp).1 he, (h.trading hp).2⟩,
    fun hp => ⟨Nat.le_trans (h.transit hp).1 he, (h.transit hp).2⟩, h.left, h.graduated⟩

theorem ledger_finalized {s : State} (h : Ledger s) (hp : s.phase = .handover) : Ledger (finalized s) :=
  ⟨h.fees, h.ownerless, h.carry, h.feeEscrow, by simp [finalized], by simp [finalized], fun _ => h.left (.inl hp), fun _ => rfl⟩

/-! The price path -/

theorem buyNet_room (s : State) (wanted : Nat) : buyNet s wanted ≤ s.target - s.reserve := Nat.min_le_right _ _

theorem price_buy {s : State} (h : Price s) (payer who n : Nat) (hn : n ≤ s.target - s.reserve)
    (hv : buyShares s n < s.virtualShares) : Price (bought s payer who n) := by
  have hq := h.quote; have ht := h.total; have hr := h.reserve
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bought]; omega
  · simp only [bought]; omega
  · simp only [bought]; omega
  · intro hf
    replace hf : s.fair = false := hf
    simp only [bought, buyShares, hf, Bool.false_eq_true, ite_false]
    exact Nat.le_trans (h.product hf) (product_grows _ _ _)
  · intro hf
    replace hf : s.fair = true := hf
    have h1 := h.issued hf
    have h2 : buyShares s n = n * fairShares := by simp [buyShares, hf]
    simp only [bought, h2]
    unfold fairShares at *
    omega
  · simp only [bought]; omega

/-- At most a tenth of the virtual shares is ever sold, whatever is burned outside. -/
theorem virtual_shares_floor {s : State} (h : Price s) (ht : 0 < s.target) : 1800 * s.target ≤ s.virtualShares := by
  have hr := h.reserve
  cases hk : s.fair
  · have hq : s.virtualQuote ≤ 10 * s.target := by
      have := h.quote; unfold quoteMult at *; omega
    have h1 := Nat.le_trans (h.product hk) (Nat.mul_le_mul_right s.virtualShares hq)
    have e1 : quoteMult * s.target * (sharesMult * s.target) = s.target * (18000 * s.target) := by
      unfold quoteMult sharesMult
      rw [Nat.mul_comm 9, Nat.mul_assoc, ← Nat.mul_assoc 9]
    have e2 : 10 * s.target * s.virtualShares = s.target * (10 * s.virtualShares) := by
      rw [Nat.mul_comm 10, Nat.mul_assoc]
    rw [e1, e2] at h1
    have := Nat.le_of_mul_le_mul_left h1 ht
    omega
  · have := h.issued hk
    unfold sharesMult fairShares at this
    omega

/-- A purchase of `n` atoms net mints at least 180 share atoms for each of them. -/
theorem minted_floor {s : State} (h : Price s) (ht : 0 < s.target) (n : Nat) (hn : n ≤ s.target - s.reserve) :
    180 * n ≤ buyShares s n := by
  have hf := virtual_shares_floor h ht
  have hq := h.quote; have hr := h.reserve
  unfold quoteMult at hq
  unfold buyShares
  split
  · unfold fairShares; omega
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc 180 * n * (s.virtualQuote + n) = n * (180 * (s.virtualQuote + n)) := by
        rw [Nat.mul_comm 180 n, Nat.mul_assoc]
    _ ≤ n * s.virtualShares := Nat.mul_le_mul_left n (by omega)

/-- A purchase never mints all virtual shares. -/
theorem minted_below {s : State} (h : Price s) (ht : 0 < s.target) (n : Nat) (hn : n ≤ s.target - s.reserve) :
    buyShares s n < s.virtualShares := by
  have hq : 0 < s.virtualQuote := by have := h.quote; unfold quoteMult at this; omega
  have hf := virtual_shares_floor h ht
  have hr := h.reserve
  unfold buyShares
  split
  · unfold fairShares; omega
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm s.virtualShares]
  exact Nat.mul_lt_mul_of_pos_right (by omega) h.shares

/-- A sale leaves the opening quote in the path of a bonding curve, and takes a two-hundredth of the shares in a fair
    launch, so it never takes more than the reserve. -/
theorem sale_in_reserve {s : State} (h : Price s) (n : Nat) (hn : n ≤ s.supply) : saleOut s n ≤ s.reserve := by
  unfold saleOut; split
  · exact Nat.le_refl _
  split
  · rename_i hk
    have h1 := h.issued hk
    have h2 := h.total
    unfold sharesMult fairShares at *
    omega
  · rename_i hk
    replace hk : s.fair = false := by simpa using hk
    have hv := h.shares
    have hw : s.virtualShares + n ≤ sharesMult * s.target := Nat.le_trans (Nat.add_le_add_left hn _) h.total
    have h1 : quoteMult * s.target * (s.virtualShares + n) ≤ s.virtualQuote * s.virtualShares :=
      Nat.le_trans (Nat.mul_le_mul_left _ hw) (h.product hk)
    have h2 : n * s.virtualQuote / (s.virtualShares + n) * (s.virtualShares + n) ≤ n * s.virtualQuote := Nat.div_mul_le_self _ _
    have h3 : (quoteMult * s.target + n * s.virtualQuote / (s.virtualShares + n)) * (s.virtualShares + n)
        ≤ s.virtualQuote * (s.virtualShares + n) := by
      rw [Nat.add_mul, Nat.mul_add s.virtualQuote]
      rw [Nat.mul_comm n s.virtualQuote] at h2 ⊢
      omega
    have h4 := Nat.le_of_mul_le_mul_right h3 (by omega : 0 < s.virtualShares + n)
    have := h.quote
    omega

theorem price_restart (s : State) (u : State) (ht : 0 < s.target) (hq : u.virtualQuote = quoteMult * s.target)
    (hv : u.virtualShares = sharesMult * s.target) (hr : u.reserve = 0) (hu : u.target = s.target) (hs : u.supply = 0) :
    Price u := by
  refine ⟨by rw [hq, hr, hu, Nat.add_zero], ?_, by rw [hv, hs, hu]; exact Nat.le_refl _,
    fun _ => by rw [hq, hv, hu]; exact Nat.le_refl _, fun _ => by rw [hv, hu]; exact Nat.le_add_right _ _, by omega⟩
  rw [hv]; exact Nat.mul_pos (by decide) ht

theorem price_sell {s : State} (h : Price s) (ht0 : 0 < s.target) (signer who dest n : Nat) (hn : n ≤ s.supply)
    (ho : saleOut s n ≤ s.reserve) : Price (sold s signer who dest n) := by
  have hq := h.quote; have ht := h.total; have hr := h.reserve; have hv := h.shares
  by_cases hs : n = s.supply
  · have he : saleOut s n = s.reserve := by simp [saleOut, hs]
    exact price_restart s _ ht0 (by simp [sold, hs]) (by simp [sold, hs]) (by simp [sold, he]) rfl (by simp [sold, hs])
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sold, hs, ite_false]; omega
    · simp only [sold, hs, ite_false]; omega
    · simp only [sold, hs, ite_false]; omega
    · intro hk
      replace hk : s.fair = false := hk
      have hg := product_grows s.virtualShares s.virtualQuote n
      rw [Nat.mul_comm (s.virtualShares + n), Nat.mul_comm s.virtualShares s.virtualQuote] at hg
      simp only [sold, saleOut, hs, hk, Bool.false_eq_true, ite_false]
      exact Nat.le_trans (h.product hk) hg
    · intro hk
      replace hk : s.fair = true := hk
      have h1 := h.issued hk
      have h2 : saleOut s n = n / fairShares := by simp [saleOut, hs, hk]
      simp only [sold, hs, ite_false, h2]
      rw [h2] at ho
      unfold fairShares at *
      omega
    · simp only [sold]; omega

theorem price_start (now : Int) (target feeBps : Nat) (fair : Bool) (h : 0 < target) : Price (start now target feeBps fair) :=
  price_restart (start now target feeBps fair) _ h rfl rfl rfl rfl rfl

/-! The balances of the holders -/

theorem balanced_buy {s : State} (h : Balanced s) (payer who n : Nat) : Balanced (bought s payer who n) := by
  intro l hl
  have hb := h l hl
  show (l.map (upd s.held who (s.held who + buyShares s n))).sum ≤ s.supply + buyShares s n
  by_cases hm : who ∈ l
  · have := sum_upd_mem s.held who (s.held who + buyShares s n) l hl hm
    omega
  · rw [sum_upd_other _ _ _ _ hm]; omega

theorem balanced_sell {s : State} (h : Balanced s) (signer who dest n : Nat) (hn : n ≤ s.held who) : Balanced (sold s signer who dest n) := by
  intro l hl
  show (l.map (upd s.held who (s.held who - n))).sum ≤ s.supply - n
  by_cases hm : who ∈ l
  · have := sum_upd_mem s.held who (s.held who - n) l hl hm
    have := h l hl
    omega
  · have := h (who :: l) (List.nodup_cons.mpr ⟨hm, hl⟩)
    simp only [List.map_cons, List.sum_cons] at this
    rw [sum_upd_other _ _ _ _ hm]; omega

theorem balanced_start (now : Int) (target feeBps : Nat) (fair : Bool) : Balanced (start now target feeBps fair) := by
  have h : ∀ l : List Nat, (l.map fun _ => 0).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact fun l _ => Nat.le_of_eq (h l)

/-! The buffer and the cap -/

/-- The fee of a purchase always suffices for the buffer that belongs to its net amount. -/
theorem fee_covers (r net fee : Nat) (h : 80 ≤ fee) : bufferFor (r + net) ≤ bufferFor r + ceilDiv (net * fee) bps := by
  have h1 := Nat.le_trans (Nat.mul_le_mul_left net h) (ceilDiv_ge (net * fee) bps (by decide))
  unfold bufferFor bufferBps bps at *
  omega

theorem bufferFor_mono {a b : Nat} (h : a ≤ b) : bufferFor a ≤ bufferFor b := by
  unfold bufferFor bufferBps bps; omega

theorem restart_issued (s : State) : issued (restart s) = 0 := by simp [issued, restart]

theorem inv_start (now : Int) (target feeBps : Nat) (fair : Bool) (h : ValidTerms target feeBps) :
    Inv target feeBps (start now target feeBps fair) := by
  refine ⟨rfl, rfl, ?_, fun _ => price_start now target feeBps fair (by have := h.target; omega), fun _ => by simp [start, bufferFor],
    fun _ => Nat.zero_le _, by simp [start], fun _ => rfl, balanced_start now target feeBps fair, rfl, fun _ => rfl⟩
  exact ⟨rfl, rfl, Nat.zero_lt_succ 4, Nat.le_refl _, fun _ => ⟨Nat.le_refl _, rfl, rfl⟩, by simp [start], by simp [start], by simp [start]⟩

theorem inv_step {target feeBps : Nat} (hv : ValidTerms target feeBps) {s t : State} (h : Inv target feeBps s)
    (st : Step s t) : Inv target feeBps t := by
  have hT := h.target; have hF := h.fee
  have htpos : 0 < s.target := by have := hv.target; omega
  cases st with
  | buy payer who wanted spend hb =>
    have ho := hb.phase
    refine ⟨hT, hF, ledger_buy h.ledger payer who _ ho, fun _ => price_buy (h.price (.inl ho)) payer who _ (buyNet_room s wanted) hb.left,
      fun _ => ?_, fun _ => Nat.le_trans (Nat.min_le_right _ _) ?_, ?_, ?_, balanced_buy h.balanced payer who _, h.mint, fun hk => ?_⟩
    · have hc := fee_covers s.reserve (buyNet s wanted) s.feeBps (by have := hv.fee; omega)
      have hb := h.buffer (.inl ho)
      simp only [bought, buyBuffer, buyFee]
      omega
    · unfold buyCap; split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    · intro hq
      simp only [bought] at hq ⊢
      split at hq
      · rename_i hc; exact hc.1
      · rw [ho] at hq; cases hq
    · intro hq
      simp only [bought] at hq ⊢
      split at hq
      · cases hq
      · rename_i hc; rw [ite_eq_right hc]; exact h.thawed ho
    · replace hk : s.fair = true := hk
      simp [bought, buyCap, hk]
  | sell signer who dest n ho h0 hn hh hm hout he =>
    refine ⟨hT, hF, ledger_sell h.ledger signer who dest n ho (Nat.le_trans hn (supply_issued (h.price (.inl ho)))),
      fun _ => price_sell (h.price (.inl ho)) htpos signer who dest n hn hout, fun _ => ?_, fun _ => ?_, by simp [sold, ho],
      fun _ => h.thawed ho, balanced_sell h.balanced signer who dest n hh, h.mint, fun hk => ?_⟩
    · by_cases e : n = s.supply
      · simp [sold, e, saleOut, bufferFor]
      · have hb := h.buffer (.inl ho)
        have hm := bufferFor_mono (Nat.sub_le s.reserve (saleOut s n))
        simp only [sold, e, ite_false, false_and]
        omega
    · by_cases e : n = s.supply
      · simp [sold, e]
      · simp only [sold, e, ite_false, issued]
        refine Nat.le_trans (Nat.min_le_right _ _) ?_
        unfold saleCap; split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    · replace hk : s.fair = true := hk
      simp [sold, saleCap, hk]
  | reopen hf hd =>
    have hw := h.price (.inr hf)
    exact ⟨hT, hF, ledger_reopen h.ledger hf, fun _ => ⟨hw.1, hw.2, hw.3, hw.4, hw.5, hw.6⟩, fun _ => h.buffer (.inr hf),
      fun _ => h.cap (.inr hf), by simp [reopenedState],
      fun _ => rfl, h.balanced, h.mint, h.flat⟩
  | recovery ho hs he =>
    exact ⟨hT, hF, ledger_recovery h.ledger ho, fun _ => price_restart s _ htpos rfl rfl rfl rfl hs,
      fun _ => by simp [recovered, restart, bufferFor], fun _ => Nat.zero_le _, by simp [recovered, restart], fun _ => rfl, h.balanced, h.mint,
      fun _ => rfl⟩
  | sweep hp he hfe =>
    refine ⟨hT, hF, ledger_sweep h.ledger hp, fun ht => ?_, h.buffer, h.cap, h.frozen, h.thawed, h.balanced, h.mint, h.flat⟩
    have hw := h.price ht
    exact ⟨hw.1, hw.2, hw.3, hw.4, hw.5, hw.6⟩
  | handover hp hf hs he hd hfe =>
    exact ⟨hT, hF, ledger_handover h.ledger hp hf hs hd, by simp [handedOver], by simp [handedOver], by simp [handedOver], by simp [handedOver],
      by simp [handedOver], h.balanced, h.mint, fun _ => rfl⟩
  | outside _ o =>
    have hl := ledger_outside h.ledger o
    obtain ⟨same, -, -, hb, hbal, -, -⟩ := o
    have hph : t.phase = s.phase := by rw [same]
    have ht2 : t.target = s.target := by rw [same]
    have hfb : t.feeBps = s.feeBps := by rw [same]
    have hrv : t.reserve = s.reserve := by rw [same]
    have hfh : t.buffer = s.buffer := by rw [same]
    have hpt : t.pot = s.pot := by rw [same]
    have hvq : t.virtualQuote = s.virtualQuote := by rw [same]
    have hvs : t.virtualShares = s.virtualShares := by rw [same]
    have hkd : t.fair = s.fair := by rw [same]
    refine ⟨by omega, by omega, hl, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_, hbal, by rw [same]; exact h.mint,
      fun hk => by rw [hpt]; exact h.flat (hkd ▸ hk)⟩
    · rw [hph] at hp
      have hw := h.price hp
      have := (hb hp).1; have := hw.total
      exact ⟨by rw [hvq, ht2, hrv]; exact hw.quote, by rw [hvs]; exact hw.shares, by rw [hvs, ht2]; omega,
        fun hk => by rw [hvq, ht2, hvs]; exact hw.product (hkd ▸ hk), fun hk => by rw [hvs, ht2, hrv]; exact hw.issued (hkd ▸ hk),
        by rw [ht2, hrv]; exact hw.reserve⟩
    · rw [hph] at hp
      rw [hrv, hfh]; exact h.buffer hp
    · rw [hph] at hp
      unfold issued; rw [hpt, ht2, hvs]; exact h.cap hp
    · rw [hph] at hp; rw [hrv, ht2]; exact h.frozen hp
    · rw [hph] at hp; rw [same]; exact h.thawed hp

theorem inv_finalized {target feeBps : Nat} {s : State} (h : Inv target feeBps s) (c : CanFinalize s) :
    Inv target feeBps (finalized s) :=
  ⟨h.target, h.fee, ledger_finalized h.ledger c.phase, by simp [finalized], by simp [finalized], by simp [finalized], by simp [finalized],
    by simp [finalized], h.balanced, h.mint, h.flat⟩

theorem inv_reachable {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : Inv target feeBps s := by
  induction h with
  | start now fair => exact inv_start now target feeBps fair hv
  | step _ _ _ st ih => exact inv_step hv ih st
  | finalize _ _ c ih => exact inv_finalized ih c

/-! ### TH-4: no handover survives a transaction -/

theorem inside_handover {rest : List Top} {s t : State} (h : Inside rest s t)
    (hs : s.phase = .handover → rest = [.finalize]) : t.phase = .handover → rest = [.finalize] := by
  induction h with
  | done => exact hs
  | step _ _ _ _ hn _ ih =>
    refine ih fun ht => ?_
    rcases hn ht with h | h
    · exact hs h
    · exact h

theorem run_handover {l : List Top} {s t : State} (h : Run l s t) (hs : s.phase = .handover → l = [.finalize]) :
    t.phase ≠ .handover := by
  induction h with
  | done => intro hp; exact absurd (hs hp) (by simp)
  | other _ _ _ _ hi _ ih =>
    exact ih (inside_handover hi fun hp => absurd (hs hp) (by simp))
  | finalize _ _ _ _ ih => exact ih (by simp [finalized])

/-- A successful transaction that starts outside the handover phase ends outside it. -/
theorem th4_no_handover_between_transactions {l : List Top} {s t : State} (h : Run l s t) (hs : s.phase ≠ .handover) :
    t.phase ≠ .handover := run_handover h fun hp => absurd hp hs

/-! ### TH-5: what a graduation moves -/

theorem handover_fixed {s t : State} (st : Step s t) (hp : s.phase = .handover) :
    t.phase = .handover ∧ t.capitalPaid = s.capitalPaid ∧ t.bufferPaid = s.bufferPaid ∧ t.vaultBefore = s.vaultBefore ∧
    t.supplyAtHandover = s.supplyAtHandover ∧ t.escrowAfter = s.escrowAfter ∧ s.escrow ≤ t.escrow := by
  cases st with
  | outside _ o => have := o.escrow; rw [o.same]; exact ⟨hp, rfl, rfl, rfl, rfl, rfl, this⟩
  | buy _ _ _ _ h => have := h.phase; rw [hp] at this; cases this
  | sweep h => exact absurd hp h
  | handover h => rcases h with h | h <;> (rw [hp] at h; cases h)
  | _ => rename_i h; first | (rw [hp] at h; cases h) | (simp_all)

theorem inside_fixed {rest : List Top} {s t : State} (h : Inside rest s t) (hp : s.phase = .handover) :
    t.capitalPaid = s.capitalPaid ∧ t.bufferPaid = s.bufferPaid ∧ t.vaultBefore = s.vaultBefore ∧
    t.supplyAtHandover = s.supplyAtHandover ∧ t.escrowAfter = s.escrowAfter ∧ s.escrow ≤ t.escrow := by
  induction h with
  | done => exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | step _ _ _ st _ _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := handover_fixed st hp
    obtain ⟨i2, i3, i4, i5, i6, i7⟩ := ih h1
    exact ⟨i2.trans h2, i3.trans h3, i4.trans h4, i5.trans h5, i6.trans h6, Nat.le_trans h7 i7⟩

/-- Whatever happens between the handover and its finalisation: if the finalisation succeeds, the
    vault holds more than at the handover by exactly the target and what buffer, pot and part of the pool held, the
    share supply is the one of the handover, and the share authority is the pool. -/
theorem th5_graduation_moves_reserve_and_fees {rest : List Top} {s t : State} (hf : s.reserve = s.target)
    (h : Inside rest (handedOver s) t) (c : CanFinalize t) :
    (finalized t).vault = s.vault + (s.target + feesKept s) ∧ (finalized t).supply = s.supply ∧
    (finalized t).authority = .pool ∧ (finalized t).reserve = 0 ∧ (finalized t).escrow = s.escrow - s.reserve := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := inside_fixed h rfl
  have he : extraCapital s ≤ feesKept s := by have := (extraCapital_le s).1; unfold feesKept; omega
  refine ⟨?_, ?_, c.authority, rfl, ?_⟩
  · show t.vault = _
    rw [c.vault, h1, h2, h3]
    show s.vault + (s.reserve + extraCapital s + (feesKept s - extraCapital s)) = _
    omega
  · show t.supply = _
    rw [c.supply, h4]; rfl
  · show t.escrow = _
    rw [c.escrow, h5]; rfl

/-! ### TH-9, Curve part, and the fixed terms -/

/-- Nothing outside the Curve, an activation of a release included, changes the terms, the reserve,
    the price path or the ledger. Shares can only be burned while the curve trades. -/
theorem th9_outside_keeps_the_curve {s t : State} (o : Outside s t) :
    t.phase = s.phase ∧ t.target = s.target ∧ t.feeBps = s.feeBps ∧ t.reserve = s.reserve ∧
    t.virtualQuote = s.virtualQuote ∧ t.virtualShares = s.virtualShares ∧ t.buffer = s.buffer ∧
    t.pot = s.pot ∧ t.poolPart = s.poolPart ∧ t.protocol = s.protocol ∧ t.ownerlessHeld = s.ownerlessHeld := by
  rw [o.same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Target and fee are those of the opening in every reachable state. -/
theorem th9_terms_never_change {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : s.target = target ∧ s.feeBps = feeBps :=
  ⟨(inv_reachable hv h).target, (inv_reachable hv h).fee⟩

/-! ### TH-11: ledger -/

theorem th11_ledger {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : Ledger s := (inv_reachable hv h).ledger

/-- Between a handover and its finalisation the escrow holds at least the amount recorded by the
    handover. Anybody may add tokens, so this is not an equality. -/
theorem th11_transit_escrow_bound {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .handover) : s.escrowAfter ≤ s.escrow :=
  ((th11_ledger hv h).transit hp).1

/-- In a handover that finalises successfully the escrow holds exactly the recorded amount in every
    state in between. -/
theorem th11_transit_escrow_exact {target feeBps : Nat} (hv : ValidTerms target feeBps) {rest : List Top}
    {s t : State} (h : Reachable target feeBps s) (hp : s.phase = .handover) (i : Inside rest s t)
    (c : CanFinalize t) : s.escrow = s.escrowAfter := by
  have h1 := th11_transit_escrow_bound hv h hp
  obtain ⟨_, _, _, _, h2, h3⟩ := inside_fixed i hp
  have := c.escrow
  omega

/-- The two identities for the lifetime counters as the program stores them. -/
theorem th11_ledger_modulo {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) :
    (s.feeAccrued % 2 ^ 64 + s.entries) % 2 ^ 64 =
      (feesKept s + s.protocol + s.paidFees % 2 ^ 64 + s.partsPaid + s.feesLost + s.extraPaid + s.bufferPaid) % 2 ^ 64 ∧
    s.ownerlessAccrued % 2 ^ 64 = (s.ownerlessHeld + s.paidOwnerless % 2 ^ 64) % 2 ^ 64 := by
  have := (th11_ledger hv h).fees; have := (th11_ledger hv h).ownerless
  omega

/-- The five lifetime counters that the program stores, and the three that only the model counts. -/
structure Lifetime where
  feeAccrued : Nat
  ownerlessAccrued : Nat
  paidFees : Nat
  paidOwnerless : Nat
  paidDonations : Nat
  entries : Nat
  partsPaid : Nat
  feesLost : Nat

def withLifetime (s : State) (l : Lifetime) : State :=
  { s with feeAccrued := l.feeAccrued, ownerlessAccrued := l.ownerlessAccrued, paidFees := l.paidFees,
           paidOwnerless := l.paidOwnerless, paidDonations := l.paidDonations, entries := l.entries,
           partsPaid := l.partsPaid, feesLost := l.feesLost }

/-- Whatever the lifetime counters show, the same steps succeed and change everything else alike. -/
theorem th11_lifetime_counters_decide_nothing {s t : State} (st : Step s t) (l : Lifetime) :
    ∃ m, Step (withLifetime s l) (withLifetime t m) := by
  cases st with
  | buy payer who wanted spend h =>
    exact ⟨⟨_, _, _, _, _, _, _, _⟩, .buy (withLifetime s l) payer who wanted spend ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩
  | sell signer who dest n h1 h2 h3 h4 h5 h6 h7 =>
    exact ⟨⟨_, _, _, _, _, _, _, _⟩, .sell (withLifetime s l) signer who dest n h1 h2 h3 h4 h5 h6 h7⟩
  | reopen h1 h2 => exact ⟨⟨_, _, _, _, _, _, _, _⟩, .reopen (withLifetime s l) h1 h2⟩
  | recovery h1 h2 h3 => exact ⟨⟨_, _, _, _, _, _, _, _⟩, .recovery (withLifetime s l) h1 h2 h3⟩
  | sweep h1 h2 h3 => exact ⟨⟨_, _, _, _, _, _, _, _⟩, .sweep (withLifetime s l) h1 h2 h3⟩
  | handover h1 h2 h3 h4 h5 h6 => exact ⟨⟨_, _, _, _, _, _, _, _⟩, .handover (withLifetime s l) h1 h2 h3 h4 h5 h6⟩
  | outside _ o =>
    refine ⟨l, .outside _ _ ⟨?_, o.escrow, o.feeEscrow, o.before, o.balanced, o.head, o.overtaken⟩⟩
    have := o.same
    rw [this]; rfl

/-- A sweep leaves the reserve, the buffer, the pot and the part of the pool where they are. The treasury gets the
    protocol's part, the ownerless money and what nobody asked for. -/
theorem th11_sweep_pays_only_what_nobody_waits_for {s : State} (h : feesOwed s ≤ s.feeEscrow) :
    (swept s).escrow = s.reserve ∧ (swept s).feeEscrow = feesKept s ∧ (swept s).buffer = s.buffer ∧ (swept s).pot = s.pot ∧
    (swept s).poolPart = s.poolPart ∧
    (swept s).treasury = s.treasury + s.protocol + s.ownerlessHeld + (s.escrow - s.reserve) + (s.feeEscrow - feesOwed s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold feesOwed at *
  simp only [swept, feesOwed]
  omega

/-! ### TH-13: the buffer -/

/-- While a curve trades, its buffer is at least 80 bps of the reserve. -/
theorem th13_buffer_follows_the_reserve {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen) : bufferFor s.reserve ≤ s.buffer :=
  (inv_reachable hv h).buffer hp

theorem th13_full_curve_holds_buffer {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen) (hf : s.reserve = s.target) :
    bufferDue s ≤ s.buffer := by
  have := (inv_reachable hv h).buffer hp
  rwa [hf] at this

theorem th13_buffer_recorded {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .handover ∨ s.phase = .graduated) : bufferDue s ≤ s.bufferPaid :=
  ((th11_ledger hv h).left hp).1

/-- **The buffer leaves by three endings only**: the handover, and for an overtaken curve the sale of the last shares and
    the recovery reset. -/
theorem th13_buffer_leaves_only_at_an_end {s t : State} (st : Step s t) (hb : t.buffer < s.buffer) :
    t = handedOver s ∨ (s.overtaken = true ∧ t.supply = 0 ∧ ((∃ signer who dest, t = sold s signer who dest s.supply) ∨ t = recovered s)) := by
  cases st with
  | handover => exact .inl rfl
  | sell signer who dest n =>
    simp only [sold] at hb
    split at hb
    · rename_i c
      obtain ⟨rfl, ho⟩ := c
      exact .inr ⟨ho, by simp [sold], .inl ⟨signer, who, dest, rfl⟩⟩
    · omega
  | recovery hp hs =>
    simp only [recovered, restart] at hb
    split at hb
    · rename_i ho; exact .inr ⟨ho, hs, .inr rfl⟩
    · omega
  | buy => simp only [bought] at hb; omega
  | outside _ o => rw [o.same] at hb; exact absurd hb (Nat.lt_irrefl _)
  | _ => exact absurd hb (Nat.lt_irrefl _)

/-- Only a handover pays the buffer, and it needs a trading curve. -/
theorem th13_only_a_handover_pays {s t : State} (st : Step s t) (hb : t.bufferPaid ≠ s.bufferPaid) :
    (s.phase = .opened ∨ s.phase = .frozen) ∧ t = handedOver s := by
  cases st with
  | handover h => exact ⟨h, rfl⟩
  | outside _ o => rw [o.same] at hb; exact absurd rfl hb
  | _ => exact absurd rfl hb

/-- A graduated curve stays graduated; so no second handover, no trade and no recovery reset follows. -/
theorem th7_graduated_is_final {s t : State} (st : Step s t) (hp : s.phase = .graduated) : t.phase = .graduated := by
  cases st with
  | sweep => exact hp
  | outside _ o => rw [o.same]; exact hp
  | buy _ _ _ _ h => have := h.phase; rw [hp] at this; cases this
  | handover h => rcases h with h | h <;> (rw [hp] at h; cases h)
  | _ => rename_i h; first | (rw [hp] at h; cases h) | (simp_all)

/-! ### TH-27: trades -/

theorem th27_reserve_within_target {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : s.reserve ≤ s.target := by
  have hi := inv_reachable hv h
  cases hp : s.phase with
  | opened => exact (hi.price (.inl hp)).reserve
  | frozen => exact (hi.price (.inr hp)).reserve
  | handover => exact Nat.le_of_eq (hi.ledger.transit hp).2
  | graduated => rw [hi.ledger.graduated hp]; exact Nat.zero_le _

/-- The ledger check of a sale never refuses a holder in a reachable state. -/
theorem th27_sale_within_reserve {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened) (n : Nat) (hn : n ≤ s.supply) :
    saleOut s n ≤ s.reserve ∧ s.reserve ≤ s.escrow := by
  have hi := inv_reachable hv h
  exact ⟨sale_in_reserve (hi.price (.inl hp)) n hn, (hi.ledger.trading (.inl hp)).1⟩

theorem th27_last_shares_take_the_reserve (s : State) : saleOut s s.supply = s.reserve := by simp [saleOut]

/-- A purchase takes out of the account that pays exactly net amount, fee and entry, which is at most what the buyer
    allowed, and puts all of it into the two escrows. -/
theorem th27_cost_within_spend {s : State} {wanted spend : Nat} (h : CanBuy s wanted spend) (payer who : Nat) :
    s.quoteHeld payer ≤ (bought s payer who (buyNet s wanted)).quoteHeld payer + spend ∧
    (bought s payer who (buyNet s wanted)).escrow + (bought s payer who (buyNet s wanted)).feeEscrow =
      s.escrow + s.feeEscrow + buyCost s (buyNet s wanted) := by
  have := h.cost
  constructor
  · simp only [bought, upd, ite_true]; omega
  · simp only [bought, buyCost]; omega

/-- The part of the reserve that selling at once what a purchase minted returns is at most the amount that went in. -/
theorem round_trip_reserve (s : State) (payer who n : Nat) (hs : 0 < s.supply ∨ s.reserve = 0)
    (hv : buyShares s n < s.virtualShares) : saleOut (bought s payer who n) (buyShares s n) ≤ n := by
  unfold saleOut
  by_cases he : buyShares s n = (bought s payer who n).supply
  · rw [ite_eq_left he]
    show s.reserve + n ≤ n
    have : buyShares s n = s.supply + buyShares s n := he
    rcases hs with h | h <;> omega
  · rw [ite_eq_right he]
    show (if s.fair then buyShares s n / fairShares else _) ≤ n
    split
    · rename_i hk
      simp [buyShares, hk, fairShares]
    rename_i hk
    replace hk : s.fair = false := by simpa using hk
    show buyShares s n * (s.virtualQuote + n) / (s.virtualShares - buyShares s n + buyShares s n) ≤ n
    have h1 : buyShares s n * (s.virtualQuote + n) ≤ n * s.virtualShares := by
      simp only [buyShares, hk, Bool.false_eq_true, ite_false]; exact Nat.div_mul_le_self _ _
    have h2 : s.virtualShares - buyShares s n + buyShares s n = s.virtualShares := by omega
    rw [h2]
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm s.virtualShares]; exact h1

/-- The part of the old pot that new shares get is at most the entry paid for it. -/
theorem entry_covers (p m i e x : Nat) (h : p * m ≤ e * i) : (p + e + x) * m / (i + m) ≤ e + x := by
  apply Nat.div_le_of_le_mul
  have h1 : x * m ≤ x * (i + m) := Nat.mul_le_mul_left x (by omega)
  calc (p + e + x) * m = p * m + e * m + x * m := by rw [Nat.add_mul, Nat.add_mul]
    _ ≤ e * i + e * m + x * (i + m) := by omega
    _ = (i + m) * (e + x) := by rw [← Nat.mul_add, Nat.mul_comm (i + m), Nat.add_mul]

/-- **Selling exactly what a purchase minted, with no step in between, never returns more than the purchase cost**, the part
    of the pot included. -/
theorem th27_round_trip {s : State} (w : Price s) (hc : s.carry < protocolParts) (hp : s.pot ≤ potCap (issued s)) (payer who n : Nat)
    (hs : 0 < s.supply ∨ s.reserve = 0) (hv : buyShares s n < s.virtualShares) :
    saleTotal (bought s payer who n) (buyShares s n) ≤ buyCost s n := by
  have h1 := round_trip_reserve s payer who n hs hv
  cases hk : s.fair
  case true =>
    have h0 : salePart (bought s payer who n) (buyShares s n) = 0 := by
      unfold salePart
      exact ite_eq_left (show (bought s payer who n).fair = true from hk)
    unfold saleTotal buyCost
    rw [h0]; omega
  have h2 := potShare_le s (buyFee s n - buyBuffer s n) hc
  have h3 := potShare_le (bought s payer who n) (saleFee (bought s payer who n) (saleOut (bought s payer who n) (buyShares s n))) (nextCarry_lt _ _)
  have h4 := saleFee_le (bought s payer who n) (saleOut (bought s payer who n) (buyShares s n))
  generalize hf : saleFee (bought s payer who n) (saleOut (bought s payer who n) (buyShares s n)) = f at h3 h4
  generalize ho : saleOut (bought s payer who n) (buyShares s n) = o at h1 h4 hf
  generalize hy : potShare (bought s payer who n) f = y at h3
  generalize hx : potShare s (buyFee s n - buyBuffer s n) = x at h2
  have ht := w.total; have hsv := w.shares
  have after : issued (bought s payer who n) = issued s + buyShares s n := by simp only [issued, bought]; omega
  have pot' : salePot (bought s payer who n) (buyShares s n) ≤ s.pot + buyEntry s n + (x + y) := by
    unfold salePot; rw [ho, hf, hy]
    have : (bought s payer who n).pot ≤ buyPot s n := Nat.min_le_left _ _
    unfold buyPot at this
    omega
  have part : salePart (bought s payer who n) (buyShares s n) ≤ buyEntry s n + (x + y) := by
    by_cases z : issued s = 0
    · have p0 : s.pot = 0 := by rw [z] at hp; simpa [potCap] using hp
      have : salePart (bought s payer who n) (buyShares s n) ≤ salePot (bought s payer who n) (buyShares s n) :=
        salePart_le _ _ (by rw [after]; omega)
      omega
    · have e : ¬ buyShares s n = (bought s payer who n).supply := by
        show ¬ buyShares s n = s.supply + buyShares s n
        rcases hs with h | h
        · omega
        · intro _
          have hq := w.quote; have hpr := w.product hk
          rw [hq, h, Nat.add_zero] at hpr
          have t0 : 0 < quoteMult * s.target := by
            unfold issued sharesMult at z; unfold quoteMult; omega
          have := Nat.le_of_mul_le_mul_left hpr t0
          unfold issued at z; omega
      unfold salePart
      rw [ite_eq_right (show ¬(bought s payer who n).fair = true by simp [bought, hk]), ite_eq_right e, after]
      refine Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ pot')) (entry_covers _ _ _ _ _ ?_)
      unfold buyEntry; rw [ite_eq_right z]
      exact ceilDiv_ge _ _ (by omega)
  have hb : buyBuffer s n ≤ buyFee s n := Nat.min_le_left _ _
  unfold saleTotal buyCost
  rw [ho, hf]
  omega

/-- **The bound of the entry.** Joining the pot adds at most a fifth to the net amount of a purchase, rounded up,
    whatever fees were paid before. -/
theorem th27_entry_bound {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State} (h : Reachable target feeBps s)
    (hp : s.phase = .opened) (n : Nat) : buyEntry s n ≤ ceilDiv (n * potCapBps) bps := by
  have hi := inv_reachable hv h
  have w := hi.price (.inl hp)
  have hc := hi.cap (.inl hp)
  have ht : 0 < s.target := by have := hv.target; have := hi.target; omega
  cases hk : s.fair
  case true =>
    have h0 := hi.flat hk
    unfold buyEntry; split
    · exact Nat.zero_le _
    · rw [h0, Nat.zero_mul]
      exact Nat.le_trans (by unfold ceilDiv; rw [Nat.div_eq_of_lt (by omega)]; exact Nat.le_refl _) (Nat.zero_le _)
  unfold buyEntry; split
  · exact Nat.zero_le _
  · rename_i z
    apply ceilDiv_le _ _ _ (by omega)
    -- The new shares cost at least the opening price.
    have price : buyShares s n * quoteMult ≤ n * sharesMult := by
      have h1 : buyShares s n * (s.virtualQuote + n) ≤ n * s.virtualShares := by
        simp only [buyShares, hk, Bool.false_eq_true, ite_false]; exact Nat.div_mul_le_self _ _
      have h2 : buyShares s n * (quoteMult * s.target) ≤ n * (sharesMult * s.target) :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by have := w.quote; omega))
          (Nat.le_trans h1 (Nat.mul_le_mul_left _ (by have := w.total; omega)))
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h2
      exact Nat.le_of_mul_le_mul_right h2 ht
    have pot : s.pot * (sharesMult * bps) ≤ issued s * (quoteMult * potCapBps) :=
      Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.div_mul_le_self _ _)
    have both : s.pot * buyShares s n * bps ≤ issued s * (n * potCapBps) := by
      have h3 := Nat.mul_le_mul_right (buyShares s n) pot
      have h4 := Nat.mul_le_mul_left (issued s * potCapBps) price
      have e1 : s.pot * (sharesMult * bps) * buyShares s n = s.pot * buyShares s n * bps * sharesMult := by ac_rfl
      have e2 : issued s * (quoteMult * potCapBps) * buyShares s n = issued s * potCapBps * (buyShares s n * quoteMult) := by ac_rfl
      have e3 : issued s * potCapBps * (n * sharesMult) = issued s * (n * potCapBps) * sharesMult := by ac_rfl
      rw [e1, e2] at h3
      rw [e3] at h4
      exact Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h4) (by decide)
    have up := Nat.mul_le_mul_left (issued s) (ceilDiv_ge (n * potCapBps) bps (by decide))
    rw [← Nat.mul_assoc (issued s) (ceilDiv _ _)] at up
    have := Nat.le_of_mul_le_mul_right (Nat.le_trans both up) (by decide)
    rwa [Nat.mul_comm (issued s)] at this

/-- The opening state of section 7.3: a new curve apart from its opening time and the ledger counters. -/
structure AtOpening (s : State) : Prop where
  phase : s.phase = .opened
  quote : s.virtualQuote = quoteMult * s.target
  shares : s.virtualShares = sharesMult * s.target
  reserve : s.reserve = 0
  reopened : s.reopened = false
  frozenAt : s.frozenAt = 0
  supply : s.supply = 0
  bound : s.bound = 0

theorem start_at_opening (now : Int) (target feeBps : Nat) (fair : Bool) : AtOpening (start now target feeBps fair) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The sale of the last shares, whoever sells and whatever was burned before. -/
theorem th27_last_sale_restores_the_opening {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened) (signer who dest : Nat) : AtOpening (sold s signer who dest s.supply) :=
  ⟨hp, by simp [sold], by simp [sold], by simp [sold, saleOut], by simp [sold], (inv_reachable hv h).thawed hp, by simp [sold], by simp [sold]⟩

/-- The quote account named in a sale receives the payment less the fee and its part of the pot. The reserve escrow pays
    price and fee, and the fee escrow keeps the fee without that part. -/
theorem th27_sale_pays_the_seller {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State} (h : Reachable target feeBps s)
    (hp : s.phase = .opened) (signer who dest n : Nat) (hn : n ≤ s.supply) :
    (sold s signer who dest n).quoteHeld dest = s.quoteHeld dest + saleTotal s n ∧
    (∀ k, k ≠ dest → (sold s signer who dest n).quoteHeld k = s.quoteHeld k) ∧
    (sold s signer who dest n).escrow + (sold s signer who dest n).feeEscrow + saleTotal s n = s.escrow + s.feeEscrow := by
  have hi := inv_reachable hv h
  have w := hi.price (.inl hp)
  have hr := sale_in_reserve w n hn
  have he := (hi.ledger.trading (.inl hp)).1
  have hf := saleFee_le s (saleOut s n)
  have h1 := salePart_le s n (Nat.le_trans hn (supply_issued w))
  have h2 := potShare_le s (saleFee s (saleOut s n)) hi.ledger.carry
  have h3 := hi.ledger.feeEscrow
  refine ⟨by simp [sold, upd], fun k hk => by simp [sold, upd, hk], ?_⟩
  unfold salePot at h1
  unfold feesOwed feesKept at h3
  simp only [sold, saleTotal]
  omega

/-- The seller of the last shares receives the whole reserve less the sale fee, which is less than the reserve unless
    that is zero, and on a bonding curve the whole pot with the pot's share of that fee. Nothing stays in the pot. -/
theorem th27_last_seller_receives_the_reserve (s : State) (signer who dest : Nat) :
    (sold s signer who dest s.supply).quoteHeld dest =
      s.quoteHeld dest + (s.reserve - saleFee s s.reserve + (if s.fair then 0 else s.pot + potShare s (saleFee s s.reserve))) ∧
    (sold s signer who dest s.supply).pot = 0 ∧ (0 < s.reserve → saleFee s s.reserve < s.reserve) := by
  refine ⟨by simp [sold, upd, saleOut, saleTotal, salePart, salePot], by simp [sold], fun h => ?_⟩
  unfold saleFee; split <;> omega

theorem th27_recovery_restores_the_opening {s : State} (hs : s.supply = 0) : AtOpening (recovered s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs, rfl⟩

/-! ### TH-7: nobody can lock a curve -/

inductive Steps : Nat → State → State → Prop
  | zero (s : State) : Steps 0 s s
  | succ (n : Nat) (s t u : State) : Step s t → Steps n t u → Steps (n + 1) s u

theorem steps_append {m n : Nat} {s t u : State} (h : Steps m s t) (g : Steps n t u) : Steps (m + n) s u := by
  induction h with
  | zero => rw [Nat.zero_add]; exact g
  | succ k _ _ _ st _ ih => rw [Nat.add_right_comm]; exact .succ _ _ _ _ st (ih g)

/-- Some purchase satisfies every condition of the program that the model has. -/
def AcceptsPurchase (s : State) : Prop := ∃ wanted spend, CanBuy s wanted spend

/-- Such a purchase is a step that raises the reserve and mints shares. -/
theorem accepted_purchase {s : State} (h : AcceptsPurchase s) :
    ∃ t, Step s t ∧ s.reserve < t.reserve ∧ s.supply < t.supply := by
  obtain ⟨wanted, spend, hb⟩ := h
  have := hb.net; have := hb.minted
  exact ⟨_, .buy s 0 0 wanted spend hb, by simp only [bought]; omega, by simp only [bought]; omega⟩

/-- A full curve accepts none, whether reopened or not. -/
theorem full_curve_refuses {s : State} (h : s.reserve = s.target) : ¬AcceptsPurchase s := by
  intro ⟨_, _, hb⟩
  have := hb.room
  omega

/-- An empty curve accepts a purchase of the whole target, unless a later epoch took its place. -/
theorem empty_accepts {s : State} (hp : s.phase = .opened) (hr : s.reserve = 0) (h : Price s)
    (ht : 0 < s.target) (hc : s.overtaken = false) : AcceptsPurchase s := by
  have hn : buyNet s s.target = s.target := by unfold buyNet; omega
  have hm := minted_floor h ht s.target (by omega)
  refine ⟨s.target, buyCost s s.target, hp, by omega, .inr hr, by omega, ?_, ?_, ?_, by omega, .inr hc⟩
  · rw [hn]; omega
  · rw [hn]; exact minted_below h ht _ (by omega)
  · rw [hn]; exact Nat.le_refl _

/-- The purchase that completes the target freezes a curve that was not reopened, so also an emptied
    one: it gets the same freeze as a new curve. -/
theorem th7_complete_funding_freezes (s : State) (payer who net : Nat) (hr : s.reopened = false) (hf : s.reserve + net = s.target) :
    (bought s payer who net).phase = .frozen ∧ (bought s payer who net).frozenAt = s.now := by simp [bought, hr, hf]

/-- A sale leaves the approvals and the owner of every other share account alone. -/
theorem other_accounts_may_burn {s : State} (signer who dest n : Nat) {k by_ amount : Nat} (hk : k ≠ who)
    (h : MayBurn s by_ k amount) : MayBurn (sold s signer who dest n) by_ k amount := by
  have h1 : (sold s signer who dest n).delegate k = s.delegate k := by
    simp only [sold]; split
    · simp [upd, hk]
    · rfl
  have h2 : (sold s signer who dest n).allowance k = s.allowance k := by
    simp only [sold]; split
    · simp [upd, hk]
    · rfl
  unfold MayBurn
  rw [h1, h2]
  exact h

/-- `n` steps lead from `s` to a state `u`, and one more, the sale of the whole supply left in `u`
    from one of the accounts, leads from `u` to `t`. The quote account named in that sale receives
    the whole reserve of `u` less the sale fee and the whole pot. -/
def LastSale (accounts : List Nat) (sign dest : Nat → Nat) (n : Nat) (s t : State) : Prop :=
  ∃ u k, Steps n s u ∧ Step u t ∧ k ∈ accounts ∧ 0 < u.supply ∧ u.held k = u.supply ∧
    MayBurn u (sign k) k u.supply ∧ t = sold u (sign k) k (dest k) u.supply ∧
    t.quoteHeld (dest k) = u.quoteHeld (dest k) + (u.reserve - saleFee u u.reserve + (if u.fair then 0 else u.pot + potShare u (saleFee u u.reserve)))

/-- An owner whom the Token program refuses because the account names the owner itself as delegate
    with too small an approval revokes it first. That is an instruction of the Token program, after
    which the owner may burn any amount. -/
theorem revoked_owner_may_burn {s : State} (hb : Balanced s) (k amount : Nat) :
    Outside s { s with delegate := upd s.delegate k none } ∧
    MayBurn { s with delegate := upd s.delegate k none } (s.owner k) k amount :=
  ⟨⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨Nat.le_refl _, rfl⟩, hb, Nat.le_refl _, fun h => absurd rfl h⟩, .inr ⟨by simp [upd], rfl⟩⟩

/-- The share accounts of an open curve are sold one after another, one instruction each. -/
theorem all_sell {target feeBps : Nat} (hv : ValidTerms target feeBps) (sign dest : Nat → Nat) (accounts : List Nat) :
    ∀ {s : State}, Reachable target feeBps s → s.phase = .opened → accounts ≠ [] → accounts.Nodup →
      (∀ k ∈ accounts, 0 < s.held k ∧ MayBurn s (sign k) k (s.held k)) → (accounts.map s.held).sum = s.supply →
      ∃ n t, n + 1 = accounts.length ∧ Reachable target feeBps t ∧ AtOpening t ∧ LastSale accounts sign dest n s t := by
  induction accounts with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons k rest ih =>
    intro s h hp _ hnd hpos hsum
    have hi := inv_reachable hv h
    simp only [List.map_cons, List.sum_cons] at hsum
    obtain ⟨hk, hrest⟩ := List.nodup_cons.mp hnd
    obtain ⟨h0, hm⟩ := hpos k (by simp)
    have st : Step s (sold s (sign k) k (dest k) (s.held k)) :=
      .sell s (sign k) k (dest k) _ hp h0 (by omega) (Nat.le_refl _) hm (sale_in_reserve (hi.price (.inl hp)) _ (by omega)) (hi.ledger.trading (.inl hp)).1
    have h' := Reachable.step _ _ h st
    cases rest with
    | nil =>
      have hall : s.held k = s.supply := by simpa using hsum
      refine ⟨0, _, rfl, h', ?_, s, k, .zero s, st, by simp, by omega, hall, hall ▸ hm, by rw [hall], ?_⟩
      · rw [hall]; exact th27_last_sale_restores_the_opening hv h hp _ k _
      · rw [hall]; exact (th27_last_seller_receives_the_reserve s _ k _).1
    | cons m more =>
      obtain ⟨n, t, h1, h2, h3, u, j, hs, hu, hj, hl⟩ := ih h' hp (by simp) hrest
        (fun j hj => by
          have hne : j ≠ k := fun e => hk (e ▸ hj)
          have he : (sold s (sign k) k (dest k) (s.held k)).held j = s.held j := by simp [sold, upd, hne]
          obtain ⟨a, b⟩ := hpos j (List.mem_cons_of_mem _ hj)
          rw [he]
          exact ⟨a, other_accounts_may_burn _ _ _ _ hne b⟩)
        (by
          show ((m :: more).map (upd s.held k (s.held k - s.held k))).sum = s.supply - s.held k
          rw [sum_upd_other _ _ _ _ hk]; omega)
      exact ⟨n + 1, t, by simp only [List.length_cons] at h1 ⊢; omega, h2, h3, u, j, .succ _ _ _ _ st hs, hu, List.mem_cons_of_mem _ hj, hl⟩

/-- A recovery reset restores the opening price path, so a purchase is accepted afterwards. -/
theorem recovery_accepts {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State} (hi : Inv target feeBps s)
    (hp : s.phase = .opened) (hs : s.supply = 0) : Step s (recovered s) ∧ (s.overtaken = false → AcceptsPurchase (recovered s)) := by
  have ht : 0 < s.target := by have := hv.target; have := hi.target; omega
  exact ⟨.recovery s hp hs (hi.ledger.trading (.inl hp)).1,
    fun hc => empty_accepts (s := recovered s) rfl rfl (price_restart s _ ht rfl rfl rfl rfl hs) ht hc⟩

/-- A trading curve is open after at most one instruction, once a frozen one has waited 600 seconds. -/
theorem opens {target feeBps : Nat} {s : State} (h : Reachable target feeBps s)
    (hp : s.phase = .opened ∨ s.phase = .frozen) (hd : s.phase = .frozen → s.now - s.frozenAt ≥ 600) :
    ∃ n t, n ≤ 1 ∧ Steps n s t ∧ Reachable target feeBps t ∧ t.phase = .opened ∧ t.supply = s.supply ∧ t.held = s.held ∧
      (∀ signer k n, MayBurn s signer k n → MayBurn t signer k n) := by
  rcases hp with hp | hp
  · exact ⟨0, s, by omega, .zero s, h, hp, rfl, rfl, fun _ _ _ m => m⟩
  · have st : Step s (reopenedState s) := .reopen s hp (hd hp)
    exact ⟨1, _, by omega, .succ 0 _ _ _ st (.zero _), .step _ _ h st, rfl, rfl, rfl, fun _ _ _ m => m⟩

/-- As long as shares are outstanding: at most `n + 1` instructions of the Curve, one reopening and
    one sale per share account, return the curve to its opening state, in which it accepts a
    purchase unless a later epoch took its place. The last of them sells what is left of the supply, and its seller receives the whole
    reserve less the sale fee and the whole pot. No recovery reset is needed.
    Assumed: the accounts cover the supply, and the Token program accepts a signer for the whole
    balance of each (`hburn`). An owner can always be that signer, but one who is also the recorded
    delegate of the account with an approval below the balance must first revoke it
    (`revoked_owner_may_burn`). The bound does not count such instructions of the Token program. -/
theorem th7_holders_can_empty_the_curve {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen)
    (hd : s.phase = .frozen → s.now - s.frozenAt ≥ 600) (accounts : List Nat) (hnd : accounts.Nodup) (sign dest : Nat → Nat)
    (hpos : ∀ k ∈ accounts, 0 < s.held k) (hburn : ∀ k ∈ accounts, MayBurn s (sign k) k (s.held k))
    (hsum : (accounts.map s.held).sum = s.supply) (hs0 : 0 < s.supply) :
    ∃ n t, n + 1 ≤ accounts.length + 1 ∧ Steps (n + 1) s t ∧ LastSale accounts sign dest n s t ∧ AtOpening t ∧
      (t.overtaken = false → AcceptsPurchase t) := by
  have hne : accounts ≠ [] := by intro he; subst he; simp at hsum; omega
  obtain ⟨a, u, ha, h1, hr, hu, hs, hh, hm⟩ := opens h hp hd
  obtain ⟨b, t, hb, hr2, h3, v, k, h4, h5, h6⟩ := all_sell hv sign dest accounts hr hu hne hnd
    (by rw [hh]; exact fun k hk => ⟨hpos k hk, hm _ _ _ (hburn k hk)⟩) (by rw [hh, hs]; exact hsum)
  have hi := inv_reachable hv hr2
  have ht : 0 < t.target := by have := hv.target; have := hi.target; omega
  have h7 := steps_append h1 h4
  exact ⟨a + b, t, by omega, steps_append h7 (.succ 0 _ _ _ h5 (.zero _)), ⟨v, k, h7, h5, h6⟩, h3,
    empty_accepts h3.phase h3.reserve (hi.price (.inl h3.phase)) ht⟩

/-- With no shares outstanding, a reopening and a recovery reset are enough, whatever reserve the
    burned shares left behind. -/
theorem th7_no_holders {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen)
    (hd : s.phase = .frozen → s.now - s.frozenAt ≥ 600) (hs : s.supply = 0) :
    ∃ n t, n ≤ 2 ∧ Steps n s t ∧ AtOpening t ∧ (t.overtaken = false → AcceptsPurchase t) := by
  obtain ⟨a, u, ha, h1, hr, hu, hs1, _, _⟩ := opens h hp hd
  obtain ⟨st, hacc⟩ := recovery_accepts hv (inv_reachable hv hr) hu (by omega)
  exact ⟨a + 1, _, by omega, steps_append h1 (.succ 0 _ _ _ st (.zero _)), th27_recovery_restores_the_opening (by omega), hacc⟩

/-- The product of the virtual amounts never falls below its opening value, and at least 1,800
    virtual shares per atom of the target are left. -/
theorem th7_price_path_bounds {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen) :
    (s.fair = false → quoteMult * target * (sharesMult * target) ≤ s.virtualQuote * s.virtualShares) ∧ 1800 * target ≤ s.virtualShares ∧
    s.virtualShares + s.supply ≤ sharesMult * target := by
  have hi := inv_reachable hv h
  have hw := hi.price hp
  rw [← hi.target]
  exact ⟨hw.product, virtual_shares_floor hw (by have := hv.target; have := hi.target; omega), hw.total⟩

/-! ### TH-30: holders are never put out of a curve -/

/-- The share mint is that of the opening, before and after a graduation, whatever resets there were. -/
theorem th30_one_share_mint {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : s.shareMint = 0 := (inv_reachable hv h).mint

/-- Only a sale, or something outside the Curve, lowers the balance of a share account, and the Token
    program accepts the signer of that sale for the amount sold. -/
theorem th30_only_an_authorised_sale {s t : State} (st : Step s t) (k : Nat) (hk : t.held k < s.held k) :
    (∃ signer dest n, s.phase = .opened ∧ MayBurn s signer k n ∧ t = sold s signer k dest n) ∨ Outside s t := by
  cases st with
  | buy payer who _ _ _ =>
    simp only [bought, upd] at hk
    split at hk
    · rename_i e; subst e; omega
    · exact absurd hk (Nat.lt_irrefl _)
  | sell signer who dest n hp _ _ _ hm =>
    simp only [sold, upd] at hk
    split at hk
    · rename_i e; subst e
      exact .inl ⟨signer, dest, n, hp, hm, rfl⟩
    · exact absurd hk (Nat.lt_irrefl _)
  | outside _ o => exact .inr o
  | _ => exact absurd hk (Nat.lt_irrefl _)

/-- The Curve gives nobody the right to burn: it changes no owner, adds no delegate and raises no
    approval. -/
theorem th30_no_new_approval {s t : State} (st : Step s t) (ho : ¬Outside s t) (k : Nat) :
    t.owner k = s.owner k ∧ (t.delegate k = s.delegate k ∨ t.delegate k = none) ∧ t.allowance k ≤ s.allowance k := by
  cases st with
  | sell signer who dest n =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [sold]; split
      · by_cases e : k = who <;> simp [upd, e]
      · exact .inl rfl
    · simp only [sold]; split
      · by_cases e : k = who
        · subst e; simp [upd]
        · simp [upd, e]
      · exact Nat.le_refl _
  | outside _ o => exact absurd o ho
  | _ => exact ⟨rfl, .inl rfl, Nat.le_refl _⟩

/-- While shares are outstanding, only a sale and the handover take contractual reserve out of the
    reserve escrow or out of the ledger. -/
theorem th30_reserve_stays {target feeBps : Nat} (hv : ValidTerms target feeBps) {s t : State}
    (h : Reachable target feeBps s) (st : Step s t) (hp : s.phase = .opened ∨ s.phase = .frozen) (hs : 0 < s.supply)
    (hr : t.reserve < s.reserve ∨ t.escrow < s.reserve) : (∃ signer who dest n, t = sold s signer who dest n) ∨ t = handedOver s := by
  have hb := ((th11_ledger hv h).trading hp).1
  cases st with
  | sell signer who dest n => exact .inl ⟨signer, who, dest, n, rfl⟩
  | handover => exact .inr rfl
  | buy => simp only [bought] at hr; omega
  | reopen => simp only [reopenedState] at hr; omega
  | recovery _ h0 => omega
  | sweep => simp only [swept] at hr; omega
  | outside _ o =>
    have := o.escrow
    have : t.reserve = s.reserve := by rw [o.same]
    omega

/-! ### TH-31: what a purchase mints -/

/-- An accepted purchase of `n` atoms net mints at least `180 x n` share atoms. -/
theorem th31_minted_per_quote_atom {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened) (wanted : Nat) :
    180 * buyNet s wanted ≤ buyShares s (buyNet s wanted) := by
  have hi := inv_reachable hv h
  exact minted_floor (hi.price (.inl hp)) (by have := hv.target; have := hi.target; omega) _ (buyNet_room s wanted)

/-- The two conditions of 1174 that do not come from the buyer's minimum never refuse a purchase. -/
theorem th31_share_conditions_hold {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened) (n : Nat) (h0 : 0 < n) (hn : n ≤ s.target - s.reserve) :
    0 < buyShares s n ∧ buyShares s n < s.virtualShares := by
  have hi := inv_reachable hv h
  have ht : 0 < s.target := by have := hv.target; have := hi.target; omega
  have := minted_floor (hi.price (.inl hp)) ht n hn
  exact ⟨by omega, minted_below (hi.price (.inl hp)) ht n hn⟩

/-- Steps in which purchases into the share accounts of `group` raise the reserve by `net` atoms
    together and none of these accounts ever has fewer shares after a step than before it. What all others do is free. -/
inductive Kept (group : List Nat) : Nat → State → State → Prop
  | done (s : State) : Kept group 0 s s
  | buys (net payer who wanted spend : Nat) (s u : State) : who ∈ group → CanBuy s wanted spend →
      Kept group net (bought s payer who (buyNet s wanted)) u → Kept group (buyNet s wanted + net) s u
  | other (net : Nat) (s t u : State) : Step s t → (∀ k ∈ group, s.held k ≤ t.held k) → Kept group net t u →
      Kept group net s u

theorem sum_mono (f g : Nat → Nat) (l : List Nat) (h : ∀ k ∈ l, f k ≤ g k) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h k (by simp); have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    omega

theorem kept_reachable {target feeBps : Nat} {group : List Nat} {net : Nat} {s t : State} (k : Kept group net s t)
    (h : Reachable target feeBps s) : Reachable target feeBps t := by
  induction k with
  | done => exact h
  | buys _ payer who wanted spend s _ _ hb _ ih => exact ih (.step _ _ h (.buy s payer who wanted spend hb))
  | other _ _ _ _ st _ _ ih => exact ih (.step _ _ h st)

theorem kept_minted {target feeBps : Nat} (hv : ValidTerms target feeBps) {group : List Nat} (hg : group.Nodup) {net : Nat}
    {s t : State} (k : Kept group net s t) (h : Reachable target feeBps s) :
    (group.map s.held).sum + 180 * net ≤ (group.map t.held).sum := by
  induction k with
  | done => exact Nat.le_refl _
  | buys _ payer who wanted spend s _ hm hb _ ih =>
    have h1 := ih (.step _ _ h (.buy s payer who wanted spend hb))
    have h2 := th31_minted_per_quote_atom hv h hb.phase wanted
    have h3 := sum_upd_mem s.held who (s.held who + buyShares s (buyNet s wanted)) group hg hm
    simp only [bought] at h1
    omega
  | other _ s t _ st hk _ ih =>
    have h1 := ih (.step _ _ h st)
    have h2 := sum_mono s.held t.held group hk
    omega

/-- Purchases of together at least `ceil(target / 180)` net whose shares are kept give at least as
    many share atoms as the target has quote atoms, whatever is burned or sold from other accounts. -/
theorem th31_kept_purchases_cover_the_target {target feeBps : Nat} (hv : ValidTerms target feeBps) {group : List Nat}
    (hg : group.Nodup) {net : Nat} {s t : State} (h : Reachable target feeBps s) (k : Kept group net s t)
    (hn : ceilDiv target 180 ≤ net) : t.target ≤ t.supply := by
  have hi := inv_reachable hv (kept_reachable k h)
  have h1 := kept_minted hv hg k h
  have h2 := hi.balanced group hg
  have h3 := ceilDiv_ge target 180 (by decide)
  have h4 := hi.target
  omega

/-! ### TH-32: a funded curve goes only to the release its holders bought into -/

/-- The binding exists exactly as long as it can: an activated release, never newer than the head,
    and always there while the curve trades with shares outstanding. -/
structure Bound (s : State) : Prop where
  head : 0 < s.head
  known : s.bound ≤ s.head
  funded : s.phase = .opened ∨ s.phase = .frozen → 0 < s.supply → 0 < s.bound

theorem bound_step {s t : State} (h : Bound s) (st : Step s t) : Bound t := by
  obtain ⟨h1, h2, h3⟩ := h
  cases st with
  | buy _ _ _ _ hb =>
    refine ⟨h1, ?_, fun _ _ => ?_⟩ <;> simp only [bought] <;> split
    · exact Nat.le_refl _
    · exact h2
    · exact h1
    · exact h3 (.inl hb.phase) (by omega)
  | sell _ _ _ n hp =>
    refine ⟨h1, ?_, fun _ hs => ?_⟩
    · simp only [sold]; split <;> omega
    · simp only [sold] at hs ⊢
      split
      · omega
      · exact h3 (.inl hp) (by omega)
  | reopen hf => exact ⟨h1, h2, fun _ hs => h3 (.inr hf) hs⟩
  | recovery _ hs => exact ⟨h1, Nat.zero_le _, fun _ (h : 0 < s.supply) => by omega⟩
  | sweep => exact ⟨h1, h2, h3⟩
  | handover => exact ⟨h1, h2, by simp [handedOver]⟩
  | outside _ o =>
    have hb : t.bound = s.bound := by rw [o.same]
    have hp : t.phase = s.phase := by rw [o.same]
    have := o.head
    refine ⟨by omega, by omega, fun hq hs => ?_⟩
    rw [hp] at hq
    have := (o.before hq).1
    rw [hb]; exact h3 hq (by omega)

theorem th32_funded_curve_is_bound {target feeBps : Nat} {s : State} (h : Reachable target feeBps s) : Bound s := by
  induction h with
  | start => exact ⟨Nat.one_pos, Nat.zero_le _, fun _ h => absurd h (Nat.lt_irrefl 0)⟩
  | step _ _ _ st ih => exact bound_step ih st
  | finalize _ _ _ ih => exact ⟨ih.head, ih.known, by simp [finalized]⟩

/-- From `s` to `t` the curve never ran empty while it traded. Everybody may do anything in between:
    trade, freeze, reopen, activate releases, open later epochs. -/
inductive Held : State → State → Prop
  | refl (s : State) : Held s s
  | tail (s t u : State) : Held s t → Step t u → (u.phase = .opened ∨ u.phase = .frozen → 0 < u.supply) → Held s u
  | finalize (s t : State) : Held s t → CanFinalize t → Held s (finalized t)

theorem th32_step_keeps_the_binding {s t : State} (st : Step s t) (hs : s.phase = .opened ∨ s.phase = .frozen → 0 < s.supply)
    (ht : t.phase = .opened ∨ t.phase = .frozen → 0 < t.supply) : t.bound = s.bound := by
  cases st with
  | buy _ _ _ _ hb =>
    have := hs (.inl hb.phase)
    simp only [bought]; split
    · omega
    · rfl
  | sell _ _ _ n hp =>
    have h : 0 < s.supply - n := ht (.inl hp)
    simp only [sold]; split
    · omega
    · rfl
  | recovery hp h0 => have := hs (.inl hp); omega
  | outside _ o => rw [o.same]
  | _ => rfl

theorem held_binding {s t : State} (h : Held s t) (hs : s.phase = .opened ∨ s.phase = .frozen → 0 < s.supply) :
    t.bound = s.bound ∧ (t.phase = .opened ∨ t.phase = .frozen → 0 < t.supply) := by
  induction h with
  | refl => exact ⟨rfl, hs⟩
  | tail _ _ _ st hu ih => exact ⟨(th32_step_keeps_the_binding st ih.2 hu).trans ih.1, hu⟩
  | finalize _ _ _ ih => exact ⟨ih.1, by simp [finalized]⟩

/-- The release recorded at the handover is the binding, and nothing changes it afterwards. -/
theorem destination_is_bound {target feeBps : Nat} {s : State} (h : Reachable target feeBps s) :
    s.phase = .handover ∨ s.phase = .graduated → s.destination = s.bound := by
  induction h with
  | start => simp [start]
  | finalize _ _ c ih => intro _; exact ih (.inl c.phase)
  | step s t _ st ih =>
    cases st with
    | buy _ _ _ _ hb =>
      intro hq; simp only [bought, hb.phase] at hq
      split at hq <;> simp at hq
    | sell _ _ _ _ hp => intro hq; simp [sold, hp] at hq
    | reopen => simp [reopenedState]
    | recovery => simp [recovered, restart]
    | sweep => exact ih
    | handover => intro _; rfl
    | outside _ o => rw [o.same]; exact ih

/-- **A funded pool can only hand over to its bound release.** Take any curve with shares outstanding
    and let anything happen, activations of newer releases included, as long as it never runs empty.
    If it is handed over or graduated afterwards, the destination is the release it was bound to. -/
theorem th32_funded_pool_goes_only_to_its_release {target feeBps : Nat} {s t : State} (h : Reachable target feeBps s)
    (hp : s.phase = .opened ∨ s.phase = .frozen) (hs : 0 < s.supply) (k : Held s t)
    (ht : t.phase = .handover ∨ t.phase = .graduated) : t.destination = s.bound ∧ 0 < s.bound := by
  have r : Reachable target feeBps t := by
    clear ht
    induction k with
    | refl => exact h
    | tail _ _ _ st _ ih => exact .step _ _ ih st
    | finalize _ _ c ih => exact .finalize _ ih c
  exact ⟨(destination_is_bound r ht).trans (held_binding k fun _ => hs).1, (th32_funded_curve_is_bound h).funded hp hs⟩

/-- A later epoch takes the place only of a curve that is bound to a release older than the head. -/
theorem th32_only_an_older_release_is_overtaken {s t : State} (st : Step s t) (h0 : s.overtaken = false) (h1 : t.overtaken = true) :
    0 < s.bound ∧ s.bound < t.head := by
  cases st with
  | outside _ o => exact (o.overtaken (by simp [h0, h1])).2
  | _ => exact absurd (h0.symm.trans h1) (by simp)

/-- Being overtaken takes nothing from the holders: the same sales, reopenings and handovers stay
    possible and pay the same, and so do purchases as long as shares are outstanding. Only the sale of the last shares
    leaves another record behind, because buffer and part of the pool then wait for nobody. -/
theorem th32_overtaken_curve_keeps_its_rights {s t : State} (st : Step s t) (hs : 0 < s.supply) (ho : ¬Outside s t) :
    ∃ u, Step { s with overtaken := true } u ∧ u.quoteHeld = t.quoteHeld ∧ u.held = t.held ∧ u.phase = t.phase ∧
      u.supply = t.supply ∧ u.capitalPaid = t.capitalPaid ∧ u.bufferPaid = t.bufferPaid ∧
      (0 < t.supply → u = { t with overtaken := true }) := by
  cases st with
  | buy payer who wanted spend h =>
    exact ⟨_, .buy { s with overtaken := true } payer who wanted spend ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, .inl hs⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | sell signer who dest n h1 h2 h3 h4 h5 h6 h7 =>
    refine ⟨_, .sell { s with overtaken := true } signer who dest n h1 h2 h3 h4 h5 h6 h7, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
    have e : n ≠ s.supply := by simp only [sold] at h; omega
    simp only [sold, e, ite_false, false_and]
    rfl
  | reopen h1 h2 => exact ⟨_, .reopen { s with overtaken := true } h1 h2, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | recovery _ h => omega
  | sweep h1 h2 h3 => exact ⟨_, .sweep { s with overtaken := true } h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | handover h1 h2 h3 h4 h5 h6 =>
    exact ⟨_, .handover { s with overtaken := true } h1 h2 h3 h4 h5 h6, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | outside _ o => exact absurd o ho

/-! ### TH-33: the money in the escrows -/

/-- In every state the fee escrow holds at least buffer, pot, part of the pool, the protocol's part and the ownerless money
    together. -/
theorem th33_fee_escrow_covers_the_counters {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) : s.buffer + s.pot + s.poolPart + s.protocol + s.ownerlessHeld ≤ s.feeEscrow :=
  (th11_ledger hv h).feeEscrow

/-- **No instruction makes or loses a unit.** What the fee escrow holds beyond its counters, and the reserve escrow beyond
    the reserve, is the same after every purchase, sale, reopening, reset and handover: a transfer and the counters
    always move by the same amount. Only a sweep pays such a surplus out, and only others can add to it. The record keeps
    the reserve through a handover, so there the reserve escrow falls below it by exactly the reserve. -/
theorem th33_no_step_makes_or_loses_money {target feeBps : Nat} (hv : ValidTerms target feeBps) {s t : State}
    (h : Reachable target feeBps s) (st : Step s t) (hw : t ≠ swept s) (ho : ¬Outside s t) :
    t.feeEscrow + feesOwed s = s.feeEscrow + feesOwed t ∧
    (t.escrow + s.reserve = s.escrow + t.reserve ∨ t = handedOver s ∧ t.escrow + s.reserve = s.escrow) := by
  have hi := inv_reachable hv h
  have h1 := hi.ledger.feeEscrow; have hc := hi.ledger.carry
  unfold feesOwed feesKept at *
  cases st with
  | buy payer who wanted spend hb =>
    have h3 := potShare_le s (buyFee s (buyNet s wanted) - buyBuffer s (buyNet s wanted)) hc
    have h4 : buyBuffer s (buyNet s wanted) ≤ buyFee s (buyNet s wanted) := Nat.min_le_left _ _
    simp only [bought, buyPot]
    omega
  | sell signer who dest n hp _ hn _ _ hr he =>
    have h3 := potShare_le s (saleFee s (saleOut s n)) hc
    have h4 := salePart_le s n (Nat.le_trans hn (supply_issued (hi.price (.inl hp))))
    have sum : (sold s signer who dest n).buffer + (sold s signer who dest n).pot + (sold s signer who dest n).poolPart
        + (if n = s.supply ∧ s.overtaken = true then s.buffer + s.poolPart + (salePot s n - salePart s n) else 0)
        = s.buffer + s.poolPart + (salePot s n - salePart s n) := by
      simp only [sold]
      by_cases e : n = s.supply
      · cases s.overtaken <;> simp [e] <;> omega
      · simp only [e, false_and, ite_false]; omega
    unfold salePot at h4 sum
    simp only [sold, salePot] at sum ⊢
    omega
  | reopen => exact ⟨rfl, .inl rfl⟩
  | recovery hp hs he =>
    simp only [recovered, restart, leftBehind]
    cases s.overtaken <;> simp only [ite_true, ite_false, reduceCtorEq] <;> omega
  | sweep => exact absurd rfl hw
  | handover hp hf hs he hd hfe =>
    refine ⟨?_, .inr ⟨rfl, ?_⟩⟩ <;> simp only [handedOver, feesKept] <;> omega
  | outside _ o => exact absurd o ho

/-- The pot of a trading curve never holds more than a fifth of the opening price per issued share. -/
theorem th33_pot_is_capped {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hp : s.phase = .opened ∨ s.phase = .frozen) : s.pot ≤ potCap (issued s) :=
  (inv_reachable hv h).cap hp

/-- **What a handover pays.** The reserve receiver gets the target and as much of pot and part of the pool as the supply has
    room for, in a fair launch at most the curve fee rate of the target, and the buffer receiver gets all the rest. The capital
    never exceeds the supply, the buffer is at least the contribution, nothing stays in the counters, and both escrows fall by
    exactly what they pay. -/
theorem th33_handover_amounts {s : State} (hf : s.reserve = s.target) (hs : s.target ≤ s.supply) (he : s.reserve ≤ s.escrow)
    (hd : bufferDue s ≤ s.buffer) (hk : feesKept s ≤ s.feeEscrow) :
    (handedOver s).capitalPaid = s.target + min (min (s.pot + s.poolPart) (capitalLimit s)) (s.supply - s.target) ∧
    (handedOver s).capitalPaid ≤ s.supply ∧
    (handedOver s).capitalPaid + (handedOver s).bufferPaid = s.target + (s.buffer + s.pot + s.poolPart) ∧
    bufferDue s ≤ (handedOver s).bufferPaid ∧ feesKept (handedOver s) = 0 ∧
    (handedOver s).escrow + (handedOver s).feeEscrow + ((handedOver s).capitalPaid + (handedOver s).bufferPaid) =
      s.escrow + s.feeEscrow := by
  have h4 := extraCapital_le s
  unfold feesKept at hk
  refine ⟨by simp only [handedOver, extraCapital]; omega, ?_, ?_, ?_, rfl, ?_⟩ <;> simp only [handedOver, feesKept] <;> omega

/-! ### The fair launch

    The kind is chosen at the opening and stays. In a fair launch money buys shares at one price, whoever comes when. -/

/-- No instruction, and nothing outside, changes the kind of a curve. -/
theorem kind_never_changes {s t : State} (st : Step s t) : t.fair = s.fair := by
  cases st with
  | outside _ o => rw [o.same]
  | _ => rfl

/-- A fair launch holds no pot and a purchase pays no entry. -/
theorem fair_no_pot_no_entry {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hk : s.fair = true) (n : Nat) : s.pot = 0 ∧ buyEntry s n = 0 := by
  have f := (inv_reachable hv h).flat hk
  refine ⟨f, ?_⟩
  unfold buyEntry; split
  · rfl
  · rw [f, Nat.zero_mul]
    unfold ceilDiv
    exact Nat.div_eq_of_lt (by omega)

/-- **Equal money, equal shares.** In any two states of fair launches with one fee, a purchase of the same net amount
    mints the same number of shares and costs the same. -/
theorem fair_equal_money_equal_shares {target feeBps other : Nat} (hv : ValidTerms target feeBps)
    (hw : ValidTerms other feeBps) {s t : State} (h : Reachable target feeBps s) (g : Reachable other feeBps t)
    (hs : s.fair = true) (ht : t.fair = true) (n : Nat) : buyShares s n = buyShares t n ∧ buyCost s n = buyCost t n := by
  refine ⟨by simp [buyShares, hs, ht], ?_⟩
  unfold buyCost buyFee
  rw [(fair_no_pot_no_entry hv h hs n).2, (fair_no_pot_no_entry hw g ht n).2, (inv_reachable hv h).fee,
    (inv_reachable hw g).fee]

/-- After a fair launch the fees add at most the fee rate of the target to the capital of the market. The bound is on what
    reaches the capital at the start; the part of the pool before it counts all fees that the buffer and the protocol leave. -/
theorem fair_fees_in_capital_within_rate {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hk : s.fair = true) : extraCapital s ≤ target * feeBps / bps := by
  have hi := inv_reachable hv h
  unfold extraCapital capitalLimit
  rw [hk, ← hi.target, ← hi.fee]
  simp only [ite_true]
  omega

/-- A trading fair launch has issued at most two hundred shares for each atom of its reserve. -/
theorem fair_issued_within_reserve {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State}
    (h : Reachable target feeBps s) (hk : s.fair = true) (hp : s.phase = .opened ∨ s.phase = .frozen) :
    issued s ≤ fairShares * s.reserve := by
  have hw := (inv_reachable hv h).price hp
  have := hw.issued hk
  unfold issued
  omega

/-- **The money comes back, in the calculation.** In every reachable open or frozen state of a fair launch with valid terms the sale
    of `200 n` shares, as many as the net amount `n` buys, is worth exactly `n` of the reserve, or at least `n` if they are all shares. It
    does not speak of who bought them or of a payment. -/
theorem fair_money_comes_back {target feeBps : Nat} (hv : ValidTerms target feeBps) {s : State} (h : Reachable target feeBps s)
    (hk : s.fair = true) (hp : s.phase = .opened ∨ s.phase = .frozen) (n : Nat) :
    n ≤ saleOut s (fairShares * n) ∧ (fairShares * n ≠ s.supply → saleOut s (fairShares * n) = n) := by
  have hw := (inv_reachable hv h).price hp
  have h1 := hw.issued hk
  have h2 := hw.total
  have even : fairShares * n / fairShares = n := Nat.mul_div_cancel_left n (by decide)
  unfold saleOut
  by_cases z : fairShares * n = s.supply
  · rw [ite_eq_left z]
    refine ⟨?_, fun q => absurd z q⟩
    unfold fairShares at *
    omega
  · rw [ite_eq_right z, ite_eq_left hk, even]
    exact ⟨Nat.le_refl _, fun _ => rfl⟩

end PerpUpG0004.CurveModel
