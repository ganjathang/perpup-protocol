/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  No instruction of the Wrapper, as a whole, creates a share in an emptied pool. A call that mints is any call to the Token program
  whose data begin with 7, 14 or 255, however many accounts it names (`NotMint`). Eleven of the fifteen instructions make no call
  with such data, whatever the accounts hold. `SettleLocked`, `RedeemResolved`, `RecoverOrphan` and the redemption of
  `ExecuteLpRequest` withdraw from Core with data that begin with 7; they make none to the Token program (`LpWithdrawals`), for
  accounts laid out as the entry point hands them over. The deposit of `ExecuteLpRequest` makes none if the share mint counts no
  share and the pool has none locked at the entry: the refresh and the fee settlement before the values are read write neither of
  the two. Joined with the entry point and with the Verifier's assertion, the statement speaks of the accounts as the chain stores
  them.
-/
import PerpUpG0004.LoaderEmptied
import PerpUpG0004.LoaderWrapperUses
import PerpUpG0004.LpWithdrawals

set_option autoImplicit false

namespace PerpUpG0004.LpNoShare

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.MintProofs
open PerpUpG0004.LpWithdrawals
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpCohortSettled (supplyOf lockedOf)

/-! ### The calls of a graduation and of a reservation -/

instance (ctx : Ptr) (target : AccountView) (size owner seeds : UInt64) : NoMint (createSigned ctx target size owner seeds) := by
  no_mint [createSigned]
instance (ctx : Ptr) (target : AccountView) : NoMint (createPool ctx target) := by no_mint [createPool]
instance (ctx : Ptr) (target : AccountView) : NoMint (createAdapter ctx target) := by no_mint [createAdapter]
instance (ctx : Ptr) (target : AccountView) : NoMint (createPortfolio ctx target) := by no_mint [createPortfolio]
instance (ctx : Ptr) (target : AccountView) : NoMint (createMatcher ctx target) := by no_mint [createMatcher]
instance (ctx : Ptr) (target mint : AccountView) (tag : UInt32) (bump : UInt64) : NoMint (createToken ctx target mint tag bump) := by
  no_mint [createToken]
instance (ctx : Ptr) : NoMint (createAccounts ctx) := by no_mint [createAccounts]
instance (arr c : Ptr) : NoMint (checkReceived arr c) := by no_mint [checkReceived]
instance (ctx arr values : Ptr) : NoMint (checkDeposited ctx arr values) := by no_mint [checkDeposited]
instance (ctx arr values : Ptr) : NoMint (openMarket ctx arr values) := by no_mint [openMarket]
instance (arr data program : Ptr) : NoMint (graduate arr data program) := by no_mint [graduate]
instance (arr data keys : Ptr) : NoMint (createReserved arr data keys) := by no_mint [createReserved]
instance (arr data program : Ptr) : NoMint (reserveMarket arr data program) := by no_mint [reserveMarket]
instance (input : UInt64) : NoMint (runIdentity input) := by no_mint [runIdentity, shape]
instance (a : AccountView) : NoMint (requirePortfolio a) := by no_mint [requirePortfolio]
instance (a : AccountView) (id : UInt64) : NoMint (requireMarket a id) := by no_mint [requireMarket]
instance (leg key id found : UInt64) : NoMint (seeLeg leg key id found) := by no_mint [seeLeg]
instance (portfolio market : AccountView) (id : UInt64) : NoMint (findLeg portfolio market id) := by no_mint [findLeg]
instance (m side raw : UInt64) : NoMint (worth m side raw) := by no_mint [worth]
instance (data side raw effective : UInt64) : NoMint (checkHeld data side raw effective) := by no_mint [checkHeld]
instance (data p profit effective : UInt64) : NoMint (checkMoney data p profit effective) := by no_mint [checkMoney]
instance (portfolio market : AccountView) (data : Ptr) : NoMint (assertPortfolio portfolio market data) := by no_mint [assertPortfolio]

/-- **`Identity`, `Graduate`, `ReserveMarket` and `AssertPortfolio` make no call that mints**, whatever the accounts hold. With
    `no_share_outside_execution` these are all instructions but those that withdraw from Core. -/
theorem no_share_by_the_others (arr data program input : UInt64) (portfolio market : AccountView) (s : SvmState) :
    Only NotMint (runIdentity input) s ∧ Only NotMint (graduate arr data program) s ∧
    Only NotMint (reserveMarket arr data program) s ∧ Only NotMint (assertPortfolio portfolio market data) s :=
  ⟨NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s⟩

instance (arr r clock : UInt64) : NoMint (LpExecuted.valued arr r clock) := by no_mint [LpExecuted.valued]

/-! ### The execution of a request -/

section
variable {room : UInt64 → Nat} {s : SvmState} {arr program count : UInt64}

/-- **`ExecuteLpRequest` for a deposit into a pool without shares** makes no call that mints. The premise is about the entry: the
    share mint counts no share and the pool has none locked. The refresh and the fee settlement come before the values are read;
    that they write neither count is proved. -/
theorem no_share_by_whole_deposit (h : LpDepositValue.Entry room s arr program count) (supply : supplyOf s (role s arr) = 0)
    (locked : lockedOf s (role s arr) = 0) : Only NotMint (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have i := h.input
  have h1 := i.low; have h2 := i.high
  have stack := h.stack
  rw [LpRequestSteps.request_split]
  refine only_bind ((quiet _ _).only _) fun ⟨way, r, clock, priced⟩ e op => ?_
  obtain ⟨rfl, us, c, party⟩ := LpRequestSteps.opened_ok op i (by omega) h.own
  dsimp only
  split
  · have k := h.known c
    obtain ⟨a, f⟩ := LpDeposited.entered i (by omega) op us c party h.deposits h.spaced h.lens h.alone (k.off 1 (by decide))
      (k.off 3 (by decide)) (k.off 4 (by decide)) (k.off 14 (by decide))
    rw [LpExecuted.priced_split]
    refine only_bind (NoMint.none _) fun x z vl => only_bind (NoMint.none _) fun _ z' rv => ?_
    have q := us.room; have q' := us.low
    obtain ⟨k0, fz, inside⟩ := LpDeposited.valued_front a f (by omega) vl
    have w1 := party.high
    rw [k0, ite_eq_left (by decide)]
    refine no_share_by_deposit ?_
    obtain ⟨ib, eb⟩ := LpTerminal.behind i (by decide)
    have at' (j : UInt64) (l : j.toNat < 13) : LpFeeCalls.acct z (arr + 8) j = role s arr (j + 1) :=
      (ib.same fz.goes.ran j l).trans (eb j l)
    have v := LpCohortCalls.values_ok rv (by omega) (by rw [at' _ (by decide)]; exact i.acc 4 (by decide))
    rw [v.total, at' _ (by decide), at' _ (by decide)]
    have mint : CallFrame.Same (role s arr 2) s z := fz.goes.lets.spares _ (i.acc 2 (by decide))
      (fun y ⟨j, l, e⟩ => e ▸ h.spaced j 2 l (by decide)) fun _ y m => by
        rcases m with rfl | ⟨j, m, rfl⟩
        · exact k.ne 2 1 (by decide)
        · exact k.off 2 (js := [3, 4, 7, 9]) (by decide) j m
    have e1 : z.readU64 (role s arr 2 + 88 + mintSupply) = 0 := (mint.word (i.acc 2 (by decide)) (by decide)).trans supply
    have e2 : z.readU64 (role s arr 1 + 88 + Pool.lockedShares) = 0 := (fz.goes.words _ (by unfold LpPassing.Kept; decide)).trans locked
    exact (congr (congrArg HAdd.hAdd e1) e2).trans rfl
  · exact NoMint.none _
end

/-! ### From the entry point, and from the Verifier's assertion -/

section
open PerpUpG0004.Loader PerpUpG0004.Loader.Wrapper

/-- The chain stores a pool and a share mint of their lengths, the mint counts no share, and the pool has none locked. -/
structure Shareless (c : Chain) (pool mint : Pubkey) : Prop where
  poolSize : (c.acctOrEmpty pool).data.size = Wrapper.poolSize.toNat
  mintSize : (c.acctOrEmpty mint).data.size = 82
  supply : byteArrayReadU64 (c.acctOrEmpty mint).data mintSupply.toNat = 0
  locked : byteArrayReadU64 (c.acctOrEmpty pool).data Pool.lockedShares.toNat = 0

/-- A pool that the Verifier asserts to be emptied has no share on the chain. The Verifier's accounts 2 and 3 are pool and share
    mint. -/
theorem shareless_of_emptied {v : Instr} (e : Loader.Verifier.EmptiedOnChain v) : Shareless v.chain (v.key 2) (v.key 3) :=
  ⟨e.poolSize, e.mintSize, e.supply, e.locked⟩

/-- The function of each instruction but `Identity`, as the entry point calls it. -/
def handler (x : Instr) (s : SvmState) (arr : UInt64) : SolanaM Unit :=
  match byteArrayRead x.data 0 with
  | 13 => settleLocked arr x.dataAt x.programAt
  | 14 => collectLocked arr x.programAt
  | 16 => requestRedeem arr x.dataAt x.programAt
  | 17 => assertPortfolio (role s arr 0) (role s arr 1) x.dataAt
  | 21 => executeLpRequest arr x.programAt (UInt64.ofNat x.metas.length)
  | _ => functionOf x arr

variable {x : Instr}

instance {α : Type} (e : UInt64) : Silent (SolanaM.fail e : SolanaM α)  :=
  ⟨fun _ _ => rfl, (by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h)⟩

/-- The functions that `functionOf` names make no call that mints. For the two that withdraw from Core, `RedeemResolved` (7) and
    `RecoverOrphan` (15), the list has their count of accounts. -/
theorem no_share_by_function {arr : UInt64} {s : SvmState} {n : Nat} (p : Placed x s arr n) (redeems : byteArrayRead x.data 0 = 7 → n = 16)
    (recovers : byteArrayRead x.data 0 = 15 → n = 13) : Only NotMint (functionOf x arr) s := by
  have room := p.room
  unfold functionOf
  split
  case h_2 o => obtain rfl := redeems o; exact no_share_by_resolved_redemption p.input (by omega) p.spaced p.lengths
  case h_6 o => obtain rfl := recovers o; exact no_share_by_recovery p.input (by omega) p.spaced p.lengths
  all_goals exact NoMint.none s

/-- The counts read at the entry of the function are those of the chain. -/
theorem counts_of {s : SvmState} {arr : UInt64} (p : Placed x s arr 21) (few : 3 ≤ x.metas.length)
    (e : Shareless x.chain (x.key 1) (x.key 2)) : supplyOf s (role s arr) = 0 ∧ lockedOf s (role s arr) = 0 :=
  ⟨((p.shows 2 (by simp; omega)).word (o := mintSupply) (by
      rw [show (x.account (2 : UInt64).toNat).data.size = 82 from e.mintSize]; decide)).trans e.supply,
    ((p.shows 1 (by simp; omega)).word (o := Pool.lockedShares) (by
      rw [show (x.account (1 : UInt64).toNat).data.size = Wrapper.poolSize.toNat from e.poolSize]; decide)).trans e.locked⟩

/-- **No accepted instruction of the Wrapper creates a share in a pool without shares**, from the loader's state. For every
    instruction but `ExecuteLpRequest` nothing is asked. For that one the chain stores its accounts 1 and 2, pool and share mint,
    as `Shareless` says. Then the function that the entry point calls, in the state in which it is called, makes no call that
    mints: its run is the same when every such call is refused. -/
theorem no_share_from_loader (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (empty : byteArrayRead x.data 0 = 21 → Shareless x.chain (x.key 1) (x.key 2)) :
    (byteArrayRead x.data 0 = 1 ∧ ∃ s input, Block x s input 40 ∧ runIdentity input s = .ok () t ∧
      Only NotMint (runIdentity input) s) ∨
    ∃ s arr n, Placed x s arr n ∧ handler x s arr s = .ok () t ∧ Only NotMint (handler x s arr) s := by
  have named (s : SvmState) (arr : UInt64) (o : byteArrayRead x.data 0 ∈ [(6 : UInt8), 7, 9, 10, 12, 15, 22, 23, 24]) :
      handler x s arr = functionOf x arr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at o
    unfold handler
    rcases o with o | o | o | o | o | o | o | o | o <;> rw [o] <;> rfl
  cases accepted_ready b h with
  | identity o _ B run => exact .inl ⟨o.op, _, _, B, run, NoMint.none _⟩
  | @founding s arr _ _ _ _ o run _ p =>
    have e := named s arr (by rcases o with ⟨o, -⟩ | ⟨o, -⟩ <;> rw [o.op] <;> decide)
    have no (z : UInt8) (n6 : z ≠ 6) (n24 : z ≠ 24) : byteArrayRead x.data 0 ≠ z := fun q => by
      rcases o with ⟨o, -⟩ | ⟨o, -⟩ <;> rw [o.op] at q
      · exact n6 q.symm
      · exact n24 q.symm
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by
      rw [e]; exact no_share_by_function p (fun q => (no 7 (by decide) (by decide) q).elim) fun q => (no 15 (by decide) (by decide) q).elim⟩
  | @passing s arr _ _ _ _ _ o _ run _ p =>
    have e := named s arr (by
      have q := List.mem_map_of_mem (f := fun z : UInt8 × Nat × Nat × UInt64 × List UInt64 => z.1) o
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at q ⊢
      rcases q with q | q | q | q | q | q | q <;> simp [q])
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by
      rw [e]; exact no_share_by_function p (fun q => by rw [q] at o; simp at o; exact o.1) fun q => by rw [q] at o; simp at o; exact o.1⟩
  | @redeeming s arr o run _ p _ =>
    have q : byteArrayRead x.data 0 = 16 := by rcases o with ⟨-, o, -⟩ | ⟨-, o⟩ <;> exact o.op
    have e : handler x s arr = requestRedeem arr x.dataAt x.programAt := by unfold handler; rw [q]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact NoMint.none _⟩
  | @settling s arr o a p =>
    have e : handler x s arr = settleLocked arr x.dataAt x.programAt := by unfold handler; rw [o.op]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact a.run, by
      rw [e]; exact no_share_by_settlement p.input p.program (by have := p.room; omega) p.spaced p.lengths⟩
  | @collecting s arr o run p =>
    have e : handler x s arr = collectLocked arr x.programAt := by unfold handler; rw [o.op]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact NoMint.none _⟩
  | @asserting s arr o run p =>
    have e : handler x s arr = assertPortfolio (role s arr 0) (role s arr 1) x.dataAt := by unfold handler; rw [o.op]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact NoMint.none _⟩
  | @depositing s arr count o two run a _ p _ =>
    have e : handler x s arr = executeLpRequest arr x.programAt count := by
      unfold handler; rw [o.op, o.accounts, UInt64.ofNat_toNat]; rfl
    obtain ⟨z1, z2⟩ := counts_of p (by rw [o.accounts]; rcases two with rfl | rfl <;> decide) (empty o.op)
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact no_share_by_whole_deposit a z1 z2⟩
  | @returning s arr count o two a p =>
    have e : handler x s arr = executeLpRequest arr x.programAt count := by
      unfold handler; rw [o.op, o.accounts, UInt64.ofNat_toNat]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact a.run, by
      rw [e]
      exact no_share_by_whole_redemption a.entry⟩

/-- The share mint of an accepted `ExecuteLpRequest` is the one that its pool records. -/
theorem execution_names (b : x.Small) {t : SvmState} (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (op : byteArrayRead x.data 0 = 21) (size : (x.account 1).data.size = Wrapper.poolSize.toNat) :
    x.key 2 = byteArrayReadPubkey (x.account 1).data Pool.shareMint.toNat := by
  have main {s : SvmState} {arr count : UInt64} (p : Placed x s arr 21) (few : 3 ≤ x.metas.length)
      (run : executeLpRequest arr x.programAt count s = .ok () t) :
      x.key 2 = byteArrayReadPubkey (x.account 1).data Pool.shareMint.toNat := by
    rw [LpRequestSteps.request_split] at run
    obtain ⟨⟨way, r, clock, priced⟩, e, o, -⟩ := bind_ok.mp run
    obtain ⟨-, -, c, -⟩ := LpRequestSteps.opened_ok o p.input (by have := p.room; omega) p.program
    have name := (p.shows 1 (by simp; omega)).name (o := Pool.shareMint) (by
      rw [show (x.account (1 : UInt64).toNat).data.size = _ from size]; decide)
    exact ((p.shows 2 (by simp; omega)).key.symm.trans c.accounts.share).trans name
  cases accepted_ready b h with
  | depositing o two run _ _ p _ => exact main p (by rw [o.accounts]; rcases two with rfl | rfl <;> decide) run
  | returning o two a p => exact main p (by rw [o.accounts]; rcases two with rfl | rfl <;> decide) a.run
  | founding o => exact (not_founding o op (by decide) (by decide)).elim
  | passing o => exact (not_passing o op (by decide)).elim
  | redeeming o => exact (not_redeeming o op (by decide)).elim
  | identity o | settling o | collecting o | asserting o => exact (o.other op (by decide)).elim

/-- **What the Verifier asserts is what keeps the Wrapper from minting.** The Verifier has accepted `AssertEmptiedV1` in the
    instruction `v`. Later the Wrapper accepts the instruction `x`, and pool and share mint are stored as they were then. If `x`
    is an `ExecuteLpRequest`, it names this pool. Then `x` makes no call that mints, in the sense of `no_share_from_loader`. -/
theorem no_share_after_assertion {v : Instr} (bv : v.Small) {u : Unit} {w : SvmState}
    (asserted : Verifier.entrypoint ACC_MEM_LO v.state = .ok u w) (op : byteArrayRead v.data 0 = 4) (b : x.Small) {t : SvmState}
    (h : entrypoint ACC_MEM_LO x.state = .ok () t)
    (names : byteArrayRead x.data 0 = 21 → x.key 1 = v.key 2)
    (pool : x.chain.acctOrEmpty (v.key 2) = v.chain.acctOrEmpty (v.key 2))
    (mint : x.chain.acctOrEmpty (v.key 3) = v.chain.acctOrEmpty (v.key 3)) :
    (byteArrayRead x.data 0 = 1 ∧ ∃ s input, Block x s input 40 ∧ runIdentity input s = .ok () t ∧
      Only NotMint (runIdentity input) s) ∨
    ∃ s arr n, Placed x s arr n ∧ handler x s arr s = .ok () t ∧ Only NotMint (handler x s arr) s := by
  refine no_share_from_loader b h fun o => ?_
  have n1 := names o
  have a := Loader.Verifier.emptied_on_chain bv asserted op
  have e := shareless_of_emptied a
  have same : x.account 1 = v.account 2 := by unfold Instr.account; rw [n1]; exact pool
  have n2 : x.key 2 = v.key 3 := (execution_names b h o (by rw [same]; exact a.poolSize)).trans (by rw [same]; exact a.shareMint)
  rw [n1, n2]
  exact ⟨by rw [pool]; exact e.poolSize, by rw [mint]; exact e.mintSize, by rw [mint]; exact e.supply, by rw [pool]; exact e.locked⟩
end

end PerpUpG0004.LpNoShare
