/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The statements about the Wrapper's functions, each applied to an accepted instruction from the loader's state. For every case of
  `Ready` one theorem uses what the case holds, so that a premise, a run or a link to the instruction that is missing there would
  not compile here. Where a statement needs a premise about the System program or about the state of the pool, it stays.
-/
import PerpUpG0004.LoaderWrapperJoined
import PerpUpG0004.LpAsked
import PerpUpG0004.LpAsserted
import PerpUpG0004.LpPayees
import PerpUpG0004.LpResolved

set_option autoImplicit false

namespace PerpUpG0004.Loader.Wrapper

open LeanSVM LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Wrapper
open PerpUpG0004.LpCollected (role held unpaid Covered)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.CallFrame (roomOf)
open PerpUpG0004.LpAsked (Zeroes Filed)

variable {x : Instr} {t : SvmState}

/-! ### The other cases -/

theorem not_founding {op : UInt8} {n : Nat} (h : Sent x 6 30 45 ∧ n = 30 ∨ Sent x 24 10 25 ∧ n = 10)
    (e : byteArrayRead x.data 0 = op) (a : op ≠ 6) (b : op ≠ 24) : False :=
  h.elim (fun q => q.1.other e a) fun q => q.1.other e b

theorem not_redeeming {op : UInt8} {P Q R : Prop} (h : P ∧ Sent x 16 10 50 ∧ Q ∨ R ∧ Sent x 16 11 50)
    (e : byteArrayRead x.data 0 = op) (a : op ≠ 16) : False := h.elim (fun q => q.2.1.other e a) fun q => q.2.other e a

theorem not_passing {op : UInt8} {n size : Nat} {p : UInt64} {own : List UInt64}
    (h : (byteArrayRead x.data 0, n, size, p, own) ∈ [((7 : UInt8), 16, 18, 1, []), (9, 10, 1, 0, []), (10, 5, 1, 0, []),
      (12, 11, 29, 1, [4]), (15, 13, 1, 0, []), (22, 12, 1, 1, [5, 11]), (23, 10, 1, 1, [2])])
    (e : byteArrayRead x.data 0 = op) (a : op ∉ [7, 9, 10, 12, 15, 22, 23]) : False := a (by
  have q := List.mem_map_of_mem (f := fun z : UInt8 × Nat × Nat × UInt64 × List UInt64 => z.1) h
  rw [← e]
  exact q)

/-! ### One theorem for each case -/

/-- **An accepted `Identity` changes nothing** but the stack that the entry point has used, and its data are the operation and the
    commitment. -/
theorem identity_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 1) :
    Sent x 1 0 33 ∧ byteArrayReadPubkey x.data 1 = ⟨COMMITMENT_0, COMMITMENT_1, COMMITMENT_2, COMMITMENT_3⟩ ∧ Keeps x t ∧
      ∃ input, runIdentity input t = .ok () t := by
  cases accepted_ready b h with
  | identity o name B run =>
    obtain ⟨-, rfl⟩ := LpFounded.identity_ok run
    exact ⟨o, name, B.keeps, _, run⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `Graduate`**: what it finds and writes, as `Founds` says it. Account 1 is the pool that it creates. -/
theorem graduate_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 6) :
    ∃ s arr, Placed x s arr 30 ∧ graduate arr x.dataAt x.programAt s = .ok () t ∧ t.readU64 (role s arr 1 + 88) = poolMagic ∧
      ∃ own bound js, LpFounded.Founds (roomOf s) s t arr 30 own bound js := by
  cases accepted_ready b h with
  | @founding s arr n own bound js o run a p =>
    obtain ⟨-, rfl⟩ | ⟨o, -⟩ := o
    · rw [functionOf, op] at run
      have f := LpFounded.accepted_founds a p.spaced p.lengths
      refine ⟨s, arr, p, run, ?_, own, bound, js, f⟩
      cases a with
      | graduate _ _ => exact f.born 1 (by decide)
    · exact (o.other op (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `ReserveMarket`**: the account of the market had no data, and every account of the instruction whose key is none
    of those of the payer, the market and the DEX keeps its bytes. -/
theorem reserve_market_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 24) : ∃ s arr, Placed x s arr 10 ∧ reserveMarket arr x.dataAt x.programAt s = .ok () t ∧
      s.readU64 (role s arr 1 + 80) = 0 ∧
      ∀ i : UInt64, i.toNat < 10 → (∀ j ∈ [(0 : UInt64), 1, 2], nameOf s arr i ≠ nameOf s arr j) →
        CallFrame.Same (role s arr i) s t := by
  cases accepted_ready b h with
  | @founding s arr n own bound js o run a p =>
    obtain ⟨o, -⟩ | ⟨-, rfl⟩ := o
    · exact (o.other op (by decide)).elim
    · rw [functionOf, op] at run
      cases a with
      | reserve _ ten deep =>
        obtain ⟨spares, none, -⟩ := LpFounded.reserve_spares run ten deep p.spaced p.lengths
        exact ⟨s, arr, p, run, none, fun i l keys => spares _ (p.input.acc i l) (fun k lk => p.spaced k i lk l) keys⟩
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- What the first byte of the data fixes for the seven instructions of `LpLeaving`: the number of accounts in the function's list,
    the length of the data, the position of the pool, the positions of what the run creates, closes or leaves as a receipt, those
    of the accounts whose key is known (`Leaving.known`), and all others that an order may write. -/
def layouts (s : SvmState) (arr : UInt64) : List (UInt8 × Nat × Nat × UInt64 × List UInt64 × List UInt64 × List UInt64) :=
  [(7, 16, 18, 1, [], [2, 3, 4, 7, 9], [2, 3, 4, 7, 9, 14, 15]), (9, 10, 1, 0, [], [1, 2, 4, 6], [1, 2, 4, 6]),
    (10, 5, 1, 0, [], [1], [1, 3]), (12, 11, 29, 1, [4], [0, 3], [0, 3, 5]), (15, 13, 1, 0, [], [2, 3, 6, 8], [2, 3, 6, 8]),
    (22, 12, 1, 1, [5, 11], [7], [7, 8]), (23, 10, 1, 1, [2], [3, 4], LpPassing.sentTo s arr)]

/-- **The seven instructions of `LpLeaving`**: an accepted one leaves what `Leaving` says, about the pool at position `p`, from the
    run of its own function (`functionOf`). Its first byte fixes the positions (`layouts`), and what its orders write, `js'`, is
    among the positions `js` given there. The list has the accounts of the instruction, but for a cancellation of eleven accounts,
    which has the request a second time. -/
theorem leaving_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 ∈ [7, 9, 10, 12, 15, 22, 23]) : ∃ s arr n p own bound js js',
      (byteArrayRead x.data 0, n, x.data.size, p, own, bound, js) ∈ layouts s arr ∧
      (x.metas.length = n ∨ byteArrayRead x.data 0 = 22 ∧ x.metas.length = 11) ∧ Placed x s arr n ∧
      functionOf x arr s = .ok () t ∧ (∀ j ∈ js', j ∈ js) ∧ LpLeaving.Leaving s t arr x.programAt n p own bound js' := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    have room := l.room
    have place : (byteArrayRead x.data 0, n, x.data.size, p, own, bound, js) ∈ layouts s arr := by
      clear l keys all
      cases a <;> simp at o <;> simp [layouts, o]
    obtain ⟨js', sub, q⟩ := LpLeaving.accepted_leaves a l.input l.program (by omega) l.spaced l.lengths keys
    exact ⟨s, arr, n, p, own, bound, js, js', place, all, l, run, sub, q⟩
  | founding o => rcases o with ⟨o, -⟩ | ⟨o, -⟩ <;> · rw [o.op] at op; exact absurd op (by decide)
  | redeeming o => rcases o with ⟨-, o, -⟩ | ⟨-, o⟩ <;> · rw [o.op] at op; exact absurd op (by decide)
  | identity o | settling o | collecting o | asserting o | depositing o | returning o =>
    rw [o.op] at op; exact absurd op (by decide)

/-- **An accepted `RedeemResolved`** made the orders of `redeeming` and has checked what `Redeemed` says. The supply of the
    share mint ends as the one of the entry minus the word at byte 1 of the instruction's data, modulo 2^64. The pool's capital in
    Core is what the fee settlement left less exactly the payment, which was at most that. -/
theorem redeem_resolved_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 7) : ∃ s arr g, Placed x s arr 16 ∧ redeemResolved arr x.dataAt x.programAt s = .ok () t ∧
      s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 ∧
      Makes (LpPayees.redeeming s arr x.dataAt g) (redeemResolved arr x.dataAt x.programAt) s ∧
      LpPayees.Redeemed s arr x.dataAt x.programAt g ∧
      LpResolved.sharesOf t arr = LpResolved.sharesOf s arr - byteArrayReadU64 x.data 1 ∧
      g.pay ≤ LpFeesSettled.capitalOf g.values (role s arr 4) ∧
      LpFeesSettled.capitalOf t (role s arr 4) = LpFeesSettled.capitalOf g.values (role s arr 4) - g.pay := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o all
    simp at o
    obtain ⟨rfl, size, rfl, rfl⟩ := o
    replace all : x.metas.length = 16 := all.resolve_right fun q => absurd q.1 (by decide)
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    obtain ⟨-, d2, d3⟩ := data_place b
    obtain ⟨g, r⟩ := LpPayees.resolved_orders (data := x.dataAt) (program := x.programAt) l.input (by omega) l.spaced l.lengths
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide)) (l.outside _ (Nat.le_refl _) (by omega))
    have red := r.2 () t run
    have word : s.readU64 (x.dataAt + 1) = byteArrayReadU64 x.data 1 := l.keeps.data_word b (by rw [size]; decide)
    obtain ⟨-, e1, e2, e3⟩ := LpResolved.resolved_ends l.input (by omega) run l.spaced l.lengths (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
      (l.apart all none (by decide) (by decide)) red.tied
    exact ⟨s, arr, g, l, run, word, r.1, red, by rw [e1, word], e2, e3⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `RequestDeposit`**: account 1 is a pool, account 4 was unused and is a request now, whose record holds what
    the instruction says (`Filed`): kind, no flags, the nonce, no lot, the keys of pool, user and the user's two token accounts,
    the amount and the minimum. Nothing else is written but by the orders (`Passes`). -/
theorem request_deposit_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 12) : ∃ s arr, Placed x s arr 11 ∧ requestDeposit arr x.dataAt x.programAt s = .ok () t ∧
      LpSteps.IsPool s (role s arr 1) x.programAt ∧ LpAsked.Unused s (role s arr 4) ∧
      Filed t (role s arr 4) kindDeposit.toUInt8 0 (byteArrayReadU32 x.data 17) 0 (x.key 1) (x.key 0) (x.key 5) (x.key 6)
        (byteArrayReadU64 x.data 1) (byteArrayReadU64 x.data 9) 0 ∧
      LpPassing.Passes s t arr 11 1 [4] [0, 3, 5] := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o all
    simp at o
    obtain ⟨rfl, size, rfl, rfl⟩ := o
    replace all : x.metas.length = 11 := all.resolve_right fun q => absurd q.1 (by decide)
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    obtain ⟨a1, -, a3, -, a4, a5⟩ := LpAsked.deposit_asked l.input l.program (by omega) run l.spaced l.lengths
      (l.apart all none (by decide) (by decide)) (l.apart all none (by decide) (by decide))
    have a4 := a4 l.data
    have key (j : UInt64) (lj : j.toNat < 11) : nameOf s arr j = x.key j.toNat := (l.shows j (by rw [all]; exact lj)).key
    rw [l.keeps.data_quad b (by rw [size]; decide), l.keeps.data_word b (by rw [size]; decide),
      l.keeps.data_word b (by rw [size]; decide), key 1 (by decide), key 0 (by decide), key 5 (by decide), key 6 (by decide)] at a4
    exact ⟨s, arr, l, run, a1, a3, a4, a5⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `CancelLpRequest`** orders at most the payment to the user of the request, for the amount less what stays `owed`,
    and is what `RequestCancelled` says. The function is given the count of the instruction's accounts. -/
theorem cancel_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 22) :
    ∃ s arr owed, Placed x s arr 12 ∧ (x.metas.length = 12 ∨ x.metas.length = 11) ∧
      cancelLpRequest arr x.programAt (UInt64.ofNat x.metas.length) s = .ok () t ∧
      (owed = 0 ∨ owed = s.readU64 (role s arr 5 + 88 + Req.amount)) ∧
      Makes (LpPayees.paying s (readPubkey s (role s arr 5 + 88 + Req.user)) ⟨role s arr 10, role s arr 7, role s arr 9,
        role s arr 8, role s arr 1, s.readU64 (role s arr 5 + 88 + Req.amount) - owed⟩)
        (cancelLpRequest arr x.programAt (UInt64.ofNat x.metas.length)) s ∧
      LpPayees.RequestCancelled s t arr x.programAt owed := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o
    simp at o
    obtain ⟨rfl, size, rfl, rfl⟩ := o
    have room := l.room
    obtain ⟨owed, two, r⟩ := LpPayees.cancel_orders (program := x.programAt) (count := UInt64.ofNat x.metas.length) l.input
      l.program (by omega)
    exact ⟨s, arr, owed, l, all.imp id (·.2), run, two, r.1, r.2 () t run⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `CollectLpRequest`** orders at most the two payments that the request records as owed, to its user, and has
    checked and closed what `RequestCollected` says. -/
theorem collect_request_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 23) : ∃ s arr, Placed x s arr 10 ∧ collectRequest arr x.programAt s = .ok () t ∧
      (let a := role s arr
        let user := readPubkey s (a 2 + 88 + Req.user)
        Makes (LpPayees.paying s user ⟨a 9, a 3, a 7, a 5, a 1, s.readU64 (a 2 + 88 + Req.owedQuote)⟩ ++
          LpPayees.paying s user ⟨a 9, a 4, a 8, a 6, a 1, s.readU64 (a 2 + 88 + Req.owedShares)⟩)
          (collectRequest arr x.programAt) s) ∧
      LpPayees.RequestCollected s t (role s arr) x.programAt := by
  cases accepted_ready b h with
  | @passing s arr p n own bound js o all run a l keys =>
    rw [functionOf, op] at run
    rw [op] at o
    simp at o
    obtain ⟨rfl, size, rfl, rfl⟩ := o
    have room := l.room
    have r := LpPayees.receipt_orders (program := x.programAt) l.input l.program (by omega)
    exact ⟨s, arr, l, run, r.1, r.2 () t run⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `RequestRedeem`.** Byte 17 of the instruction's data decides whether it has ten accounts or eleven. If the System
    program fills a new lot with zeros (`Zeroes`, needed only with a lot), account 1 is a pool, account 4 was unused and is a
    request now, whose record holds what the instruction says (`Filed`): kind, flags, the nonce, the number of the lot, the keys of
    pool, user and the user's two token accounts, the shares, the minimum and the most that is forfeited. With ten accounts there
    is no lot, and the list repeats the request in its place. With eleven, account 10 was unused and is a lot without shares now.
    Nothing else is written but by the orders. -/
theorem request_redeem_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 16) : ∃ s arr, Placed x s arr 11 ∧ requestRedeem arr x.dataAt x.programAt s = .ok () t ∧
      x.metas.length = (if redeemFlags x &&& flagNoLock == 0 then 11 else 10) ∧
      ((x.metas.length = 11 → Zeroes (roomOf s) s arr x.programAt 11 9 10) →
        LpSteps.IsPool s (role s arr 1) x.programAt ∧ LpAsked.Unused s (role s arr 4) ∧
          Filed t (role s arr 4) kindRedemption.toUInt8 (byteArrayRead x.data 17) (byteArrayReadU32 x.data 22)
            (byteArrayReadU32 x.data 18) (x.key 1) (x.key 0) (x.key 6) (x.key 5) (byteArrayReadU64 x.data 1)
            (byteArrayReadU64 x.data 9) (byteArrayReadU64 x.data 26) ∧
          (x.metas.length = 10 ∧ role s arr 10 = role s arr 4 ∨ x.metas.length = 11 ∧ LpAsked.Unused s (role s arr 10) ∧
            t.readU64 (role s arr 10 + 88) = lotMagic ∧ t.readU64 (role s arr 10 + 88 + Lot.lock) = 0) ∧
          LpPassing.Passes s t arr 11 1 [4, 10] [0, 3, 5]) := by
  cases accepted_ready b h with
  | @redeeming s arr o run a l keys =>
    have size : x.data.size = 50 := o.elim (·.2.1.bytes) (·.2.bytes)
    have byte : s.readU8 (x.dataAt + 17) = byteArrayRead x.data 17 := l.keeps.data_byte b (o := 17) (by rw [size]; decide)
    have room := l.room
    refine ⟨s, arr, l, run, ?_, fun zero => ?_⟩
    · unfold LpAsked.Lotless at o
      rw [byte] at o
      unfold redeemFlags
      rcases o with ⟨q, o, -⟩ | ⟨q, o⟩
      · rw [o.accounts, ite_eq_right]
        intro z; rw [z] at q; exact absurd q (by decide)
      · rw [o.accounts, ite_eq_left]
        simpa using q
    · have a := a fun q => zero (o.elim (fun z => absurd z.1 q) (·.2.accounts))
      cases a with
      | redeem _ kq =>
        have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
        have lot (q : ¬ LpAsked.Lotless s x.dataAt) : CallRules.KeyApart s arr 10 [0, 3, 4, 5] ∧
            Zeroes (roomOf s) s arr x.programAt 11 9 10 :=
          have all := o.elim (fun z => absurd z.1 q) (·.2.accounts)
          ⟨l.apart all none (by decide) (by decide), zero all⟩
        obtain ⟨a1, -, a3, -, a4, a5, a6⟩ := LpAsked.redeem_asked l.input l.program (by omega) run l.spaced l.lengths keys kq
          (fun q => o.elim (·.2.2) fun z => absurd q z.1) lot
        have a4 := a4 l.data
        have many : 10 ≤ x.metas.length := o.elim (fun q => Nat.le_of_eq q.2.1.accounts.symm) fun q => by rw [q.2.accounts]; decide
        have key (j : UInt64) (lj : j.toNat < 10) : nameOf s arr j = x.key j.toNat := (l.shows j (by omega)).key
        rw [byte, l.keeps.data_quad b (by rw [size]; decide), l.keeps.data_quad b (by rw [size]; decide),
          l.keeps.data_word b (by rw [size]; decide), l.keeps.data_word b (by rw [size]; decide),
          l.keeps.data_word b (by rw [size]; decide), key 1 (by decide), key 0 (by decide), key 6 (by decide),
          key 5 (by decide)] at a4
        refine ⟨a1, a3, a4, ?_, a6⟩
        rcases o with ⟨-, o, e⟩ | ⟨q, o⟩
        · exact .inl ⟨o.accounts, e⟩
        · exact .inr ⟨o.accounts, a5.resolve_left fun e =>
            (lot q).1 4 (by simp) (congrArg (fun y => readPubkey s (y + 8)) e)⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `SettleLocked`**: the epoch record holds the epoch, the locked shares and the payment, no shares are locked, the
    epoch is the next one, and the unpaid amount is higher by exactly the payment. -/
theorem settle_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 13) :
    ∃ s arr, Placed x s arr 17 ∧ settleLocked arr x.dataAt x.programAt s = .ok () t ∧
      let a := role s arr
      LpCohortCalls.EndWritten t (a 15) (LpCohortSettled.epochOf s a) (LpCohortSettled.lockedOf s a)
          (LpCohortSettled.setAside t a) ∧ LpCohortSettled.lockedOf t a = 0 ∧
        (LpCohortSettled.epochOf t a).toNat = (LpCohortSettled.epochOf s a).toNat + 1 ∧
        (unpaid t (a 1)).toNat = (unpaid s (a 1)).toNat + (LpCohortSettled.setAside t a).toNat := by
  cases accepted_ready b h with
  | @settling s arr _ a l =>
    obtain ⟨q1, q2, q3, q4, -⟩ := LpCohortSettled.settling_books a
    exact ⟨s, arr, l, a.run, q1, q2, q3, q4⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | collecting o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `CollectLocked`**: the unpaid amount falls by exactly the amount due, and if it was `Covered` by the
    release escrow at the entry, so does the balance of the escrow, and it is `Covered` at the exit. -/
theorem collect_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 14) :
    ∃ s arr, Placed x s arr 8 ∧ collectLocked arr x.programAt s = .ok () t ∧
      let due := LpCollected.dueOf s (role s arr 2) (role s arr 3)
      (unpaid t (role s arr 1)).toNat + due.toNat = (unpaid s (role s arr 1)).toNat ∧
        (Covered s (role s arr 1) (role s arr 4) → (held t (role s arr 4)).toNat + due.toNat = (held s (role s arr 4)).toNat ∧
          Covered t (role s arr 1) (role s arr 4)) := by
  cases accepted_ready b h with
  | @collecting s arr o run l =>
    have none : pairsOf (byteArrayRead x.data 0) = none := by rw [op]; rfl
    have room := l.room
    have two : CallRules.KeyApart s arr 2 [4] := l.apart o.accounts none (by decide) (by decide)
    exact ⟨s, arr, l, run, LpCollected.collect_keeps_covered l.input l.program (by omega) run l.spaced l.lengths
      (l.apart o.accounts none (by decide) (by decide)) fun e => two 4 (.head _) (congrArg (fun a => readPubkey s (a + 8)) e)⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | asserting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `AssertPortfolio`**: the two accounts of the instruction, with their data on the chain, are a portfolio and the
    market with the number that the instruction names, every selected condition holds, and nothing has changed. What `Holds`
    reads at `x.dataAt` is the data of the instruction, by `Placed.keeps`. -/
theorem assert_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 17) :
    ∃ s arr, Placed x s arr 2 ∧ assertPortfolio (role s arr 0) (role s arr 1) x.dataAt s = .ok () t ∧ t = s ∧
      let dp := (x.account 0).data
      let dm := (x.account 1).data
      let id := byteArrayReadU64 x.data Said.marketId.toNat
      LpAsserted.Portfolio s (role s arr 0) dp ∧ LpAsserted.Market s (role s arr 1) dm id ∧
        ∃ l, LpAsserted.PositionOf dp (x.key 1) id l ∧ LpAsserted.Holds s x.dataAt
          (Percolator.Rec.Portfolio.readBytes dp) (Percolator.Rec.Market.readBytes dm) l := by
  cases accepted_ready b h with
  | @asserting s arr o run l =>
    have shown (i : UInt64) (li : i.toNat < 2) : LpAsserted.Shown (x.account i.toNat).data s (role s arr i) := by
      have q := l.shows i (by rw [o.accounts]; exact li)
      exact ⟨q.size.symm, fun k lk => (q.bytes k (q.size ▸ lk)).symm⟩
    obtain ⟨same, a1, a2, leg, a3, a4⟩ := LpAsserted.accepted_holds run (l.input.acc 0 (by decide)) (shown 0 (by decide))
      (shown 1 (by decide))
    have id : s.readU64 (x.dataAt + Said.marketId) = byteArrayReadU64 x.data Said.marketId.toNat :=
      l.keeps.data_word b (by rw [o.bytes]; decide)
    have key : readPubkey s (role s arr 1 + 8) = x.key 1 := (l.shows 1 (by rw [o.accounts]; decide)).key
    rw [id] at a2 a3
    rw [key] at a3
    exact ⟨s, arr, l, run, same, a1, a2, leg, a3, a4⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | depositing o | returning o => exact (o.other op (by decide)).elim

/-- **An accepted `ExecuteLpRequest`.** `count` is the number of the instruction's accounts. For a request to deposit the run made
    the orders of `depositing` and is `Deposited`, for the plan `g`; for a request to redeem it made those of one ending `w` and is
    what `Requested` says of it. The stored kind of the request decides which. -/
theorem execute_from_loader (b : x.Small) (h : entrypoint ACC_MEM_LO x.state = .ok () t) (op : byteArrayRead x.data 0 = 21) :
    ∃ s arr count, Sent x 21 count.toNat 1 ∧ (count = 20 ∨ count = 21) ∧ Placed x s arr 21 ∧
      executeLpRequest arr x.programAt count s = .ok () t ∧
      (s.readU8 (role s arr 14 + 88 + Req.kind) = 0 ∧ (∃ g : LpDepositValue.Plan (LpDepositValue.amountOf s arr),
          Makes (LpDepositValue.depositing s arr (LpDepositValue.userOf s arr) g) (executeLpRequest arr x.programAt count) s ∧
          LpDepositValue.Deposited s t arr x.programAt count g) ∨
        s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0 ∧ ∃ w, Makes (LpRequested.ordersOf s arr w)
          (executeLpRequest arr x.programAt count) s ∧ LpRequested.Requested (roomOf s) s t arr x.programAt count w) := by
  cases accepted_ready b h with
  | @depositing s arr count o two run e _ l _ =>
    obtain ⟨g, r⟩ := LpDepositValue.deposit_orders e
    exact ⟨s, arr, count, o, two, l, run, .inl ⟨e.deposits, g, r.1, r.2 () t run⟩⟩
  | @returning s arr count o two a l =>
    obtain ⟨w, r⟩ := LpRequested.request_orders a.entry
    exact ⟨s, arr, count, o, two, l, a.run, .inr ⟨a.entry.redeems, w, r.1, r.2 () t a.run⟩⟩
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o => exact (o.other op (by decide)).elim

end PerpUpG0004.Loader.Wrapper
