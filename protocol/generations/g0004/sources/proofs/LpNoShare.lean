/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  No instruction of the Wrapper, as a whole, creates a share in an emptied pool. Fourteen of the fifteen instructions make no call
  that mints, whatever the accounts hold. The fifteenth, `ExecuteLpRequest`, makes none unless it executes a deposit, and then
  none if the share mint counts no share and the pool has none locked at the entry: the refresh and the fee settlement before the
  values are read write neither of the two. Joined with the entry point and with the Verifier's assertion, the statement speaks of
  the accounts as the chain stores them.
-/
import PerpUpG0004.LoaderEmptied
import PerpUpG0004.LoaderWrapperUses
import PerpUpG0004.MintProofs

set_option autoImplicit false

namespace PerpUpG0004.LpNoShare

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper PerpUpG0004.MintProofs
open PerpUpG0004.LpCollected (role)
open PerpUpG0004.LpBank (nameOf)
open PerpUpG0004.LpCohortSettled (supplyOf lockedOf)

/-! ### The calls of a graduation and of a reservation -/

/-- The signer seeds of the pool are written behind `p + o`. -/
theorem signer_words {lo : Nat} {p o ctx v : UInt64} {s t : SvmState} (h : poolSigner (p + o) ctx s = .ok v t) (l : lo ≤ o.toNat)
    (w : o.toNat ≤ 4000) : Kept p lo s t := by
  have e32 : (o + 32).toNat = o.toNat + 32 := by rw [UInt64.toNat_add]; simp; omega
  unfold poolSigner poolSeeds at h
  obtain ⟨_, _, h1, h5⟩ := bind_ok.mp h
  obtain ⟨_, _, l1, h1⟩ := bind_ok.mp h1
  obtain rfl := (load64_ok.mp l1).2.symm
  obtain ⟨_, _, l2, h1⟩ := bind_ok.mp h1
  obtain rfl := (load64_ok.mp l2).2.symm
  obtain ⟨_, _, l3, h1⟩ := bind_ok.mp h1
  obtain rfl := (load8_ok.mp l3).2.symm
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h1
  rw [UInt64.add_assoc p o 32] at h4
  refine (start_kept h3 l (by omega)).trans ((part_kept h4 ?_ ?_ ?_ ?_).trans (signer_kept h5 l (by omega) (by decide)))
  all_goals simp [UInt64.toNat_add]
  all_goals omega

theorem owned_words {lo : Nat} {p o ctx v bump : UInt64} {tag : UInt32} {s t : SvmState}
    (h : ownedSigner (p + o) ctx tag bump s = .ok v t) (l : lo ≤ o.toNat) (w : o.toNat ≤ 4000) : Kept p lo s t := by
  unfold ownedSigner at h
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l1).2.symm
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain rfl := (load8_ok.mp l2).2.symm
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l3).2.symm
  obtain ⟨_, _, l4, h⟩ := bind_ok.mp h
  obtain rfl := (key_same_state l4).symm
  obtain ⟨_, _, h3, h5⟩ := bind_ok.mp h
  exact (start_kept h3 l (by omega)).trans (signer_kept h5 l (by omega) (by decide))

theorem numbered_words {lo : Nat} {p o ctx bump : UInt64} {tag : UInt32} {u : Unit} {s t : SvmState}
    (h : numberedSeeds (p + o) ctx tag bump s = .ok u t) (l : lo ≤ o.toNat) (w : o.toNat ≤ 4000) : Kept p lo s t := by
  have e32 : (o + 32).toNat = o.toNat + 32 := by rw [UInt64.toNat_add]; simp; omega
  unfold numberedSeeds at h
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l1).2.symm
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain rfl := (load8_ok.mp l2).2.symm
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l3).2.symm
  obtain ⟨_, _, l4, h⟩ := bind_ok.mp h
  obtain rfl := (key_same_state l4).symm
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h
  rw [UInt64.add_assoc p o 32] at h4
  refine (start_kept h3 l (by omega)).trans (part_kept h4 ?_ ?_ ?_ ?_)
  all_goals simp [UInt64.toNat_add]
  all_goals omega

theorem matcher_words {lo : Nat} {p o ctx : UInt64} {u : Unit} {s t : SvmState}
    (h : matcherSeeds (p + o) ctx s = .ok u t) (l : lo ≤ o.toNat) (w : o.toNat ≤ 4000) : Kept p lo s t := by
  have e32 : (o + 32).toNat = o.toNat + 32 := by rw [UInt64.toNat_add]; simp; omega
  unfold matcherSeeds at h
  obtain ⟨_, _, h0, h⟩ := bind_ok.mp h
  obtain ⟨_, _, l1, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l1).2.symm
  obtain ⟨_, _, l2, h⟩ := bind_ok.mp h
  obtain rfl := (load8_ok.mp l2).2.symm
  obtain ⟨_, _, l3, h⟩ := bind_ok.mp h
  obtain rfl := (load64_ok.mp l3).2.symm
  obtain ⟨_, _, l4, h⟩ := bind_ok.mp h
  obtain rfl := (key_same_state l4).symm
  obtain ⟨_, _, h3, h4⟩ := bind_ok.mp h
  rw [UInt64.add_assoc p o 32] at h4
  refine (store32_kept h0 ?_ ?_).trans ((start_kept h3 l (by omega)).trans (part_kept h4 ?_ ?_ ?_ ?_))
  all_goals simp [UInt64.toNat_add]
  all_goals omega

/-- An instruction for another number of accounts than three, signer seeds behind it, and the call. -/
theorem count_tail {buf program list data len count infos n k : UInt64} {S : SolanaM Ptr} [NoMint S] (c : count ≠ 3)
    (keeps : ∀ s v t, S s = .ok v t → Kept buf 40 s t) (s : SvmState) :
    Only NotMint (CPI.writeInstruction buf program list count data len >>= fun _ => S >>= fun seeds =>
      sysInvokeSignedC buf infos n seeds k >>= fun rc => SolanaM.require (rc == 0) rc) s :=
  only_bind (NoMint.none _) fun _ _ h1 => only_bind (NoMint.none _) fun _ _ h2 =>
    only_bind (other_count ((read_kept (keeps _ _ _ h2) (by decide) (by decide)).trans (instruction_words h1).1) c)
      fun _ _ _ => NoMint.none _

/-- A call with three accounts whose data are the one byte `b`, signed by the pool. -/
theorem byte_tail {buf arr j ctx : UInt64} {b : UInt8} (b7 : b ≠ 7) (b14 : b ≠ 14) (s : SvmState) :
    Only NotMint (storeU8 buf 256 b >>= fun _ => keyAt arr j >>= fun key =>
      CPI.writeInstruction buf key (buf + 40) 3 (buf + 256) 1 >>= fun _ => poolSigner (buf + 264) ctx >>= fun seeds =>
      sysInvokeSignedC buf (buf + 88) 3 seeds 1 >>= fun rc => SolanaM.require (rc == 0) rc) s := by
  refine only_bind (NoMint.none _) fun _ t h1 => only_bind (NoMint.none _) fun _ u h2 => only_bind (NoMint.none _) fun _ v h3 =>
    only_bind (NoMint.none _) fun _ w h4 => only_bind (other_data (data := buf + 256) (b := b) ?_ ?_ b7 b14) fun _ _ _ =>
    NoMint.none _
  all_goals rw [key_same_state h2] at h3
  · exact (read_kept (signer_words (lo := 40) h4 (by decide) (by decide)) (by decide) (by decide)).trans (instruction_words h3).2.1
  · rw [signer_words (lo := 257) h4 (by decide) (by decide) 256 (by decide), (instruction_words h3).2.2.2 256 (by decide),
      store8_ok.mp h1]
    simp [SvmState.writeU8]

instance (ctx arr : Ptr) : NoMint (callHandover ctx arr) := ⟨fun s => by
  unfold callHandover
  iterate 38 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact count_tail (by decide) (fun _ _ _ h => signer_words h (by decide) (by decide)) _⟩

instance (ctx arr : Ptr) : NoMint (callInitAdapter ctx arr) := ⟨fun s => by
  unfold callInitAdapter
  iterate 27 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ _ h1 => only_bind (NoMint.none _) fun _ _ h2 => only_bind (NoMint.none _) fun _ _ h3 =>
    only_bind (other_count (count := 5) ?_ (by decide)) fun _ _ _ => NoMint.none _
  exact (read_kept ((numbered_words (lo := 40) h2 (by decide) (by decide)).trans (signer_kept h3 (by decide) (by decide)
    (by decide))) (by decide) (by decide)).trans (instruction_words h1).1⟩

instance (arr : Ptr) : NoMint (callRecord arr) := ⟨fun s => by
  unfold callRecord
  iterate 8 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ _ h1 => only_bind (other_count (count := 2) (instruction_words h1).1 (by decide))
    fun _ _ _ => NoMint.none _⟩

instance (arr : Ptr) : NoMint (callCrank arr) := ⟨fun s => by
  unfold callCrank
  iterate 11 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ _ h1 => only_bind (other_count (count := 4) (instruction_words h1).1 (by decide))
    fun _ _ _ => NoMint.none _⟩

instance (ctx : Ptr) (target source : AccountView) (op : UInt8) (amount : UInt64) :
    NoMint (callDeposit ctx target source op amount) := ⟨fun s => by
  unfold callDeposit
  iterate 17 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact count_tail (by decide) (fun _ _ _ h => signer_words h (by decide) (by decide)) _⟩

instance (ctx arr : Ptr) : NoMint (callInitPortfolio ctx arr) := ⟨fun s => by
  unfold callInitPortfolio
  refine only_bind (NoMint.none _) fun buf _ _ => ?_
  iterate 6 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ _ h1 => only_bind (NoMint.none _) fun _ _ h2 => only_bind (NoMint.none _) fun _ _ h3 =>
    only_bind (NoMint.none _) fun _ _ h4 => only_bind (NoMint.none _) fun _ _ h5 => ?_
  refine only_bind (NoMint.none _) fun _ _ l1 => only_bind (NoMint.none _) fun _ _ s1 => only_bind (NoMint.none _) fun _ _ l2 =>
    only_bind (NoMint.none _) fun _ _ s2 => only_bind (NoMint.none _) fun _ _ l3 => only_bind (NoMint.none _) fun _ _ s3 =>
    only_bind (NoMint.none _) fun _ _ l4 => only_bind (NoMint.none _) fun _ _ s4 =>
    only_bind (other_data (data := buf + 256) (b := 5) ?_ ?_ (by decide) (by decide)) fun _ _ _ => NoMint.none _
  all_goals
    obtain rfl := key_same_state h2
    obtain rfl := (load64_ok.mp l1).2
    obtain rfl := (load64_ok.mp l2).2
    obtain rfl := (load64_ok.mp l3).2
    obtain rfl := (load64_ok.mp l4).2
    have keeps := (signer_words (lo := 257) h4 (by decide) (by decide)).trans ((owned_words h5 (by decide) (by decide)).trans
      ((store64_kept s1 (by decide) (by decide)).trans ((store64_kept s2 (by decide) (by decide)).trans
        ((store64_kept s3 (by decide) (by decide)).trans (store64_kept s4 (by decide) (by decide))))))
  · exact (read_kept keeps (by decide) (by decide)).trans (instruction_words h3).2.1
  · rw [keeps 256 (by decide), (instruction_words h3).2.2.2 256 (by decide), store8_ok.mp h1]
    simp [SvmState.writeU8]⟩

instance (ctx arr : Ptr) : NoMint (callBindMatcher ctx arr) := ⟨fun s => by
  unfold callBindMatcher
  iterate 7 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact byte_tail (by decide) (by decide) _⟩

instance (ctx arr : Ptr) : NoMint (closeReceiver ctx arr) := ⟨fun s => by
  unfold closeReceiver
  iterate 7 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact byte_tail (by decide) (by decide) _⟩

instance (ctx arr values : Ptr) : NoMint (callInitMatcher ctx arr values) := ⟨fun s => by
  unfold callInitMatcher
  iterate 19 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ _ h1 => only_bind (NoMint.none _) fun _ _ h2 => only_bind (NoMint.none _) fun _ _ h3 =>
    only_bind (other_count (count := 1) ?_ (by decide)) fun _ _ _ => NoMint.none _
  exact (read_kept ((matcher_words (lo := 40) h2 (by decide) (by decide)).trans (signer_kept h3 (by decide) (by decide)
    (by decide))) (by decide) (by decide)).trans (instruction_words h1).1⟩

instance (token account mint : AccountView) (owner : Ptr) : NoMint (tokenInitializeAccount3 token account mint owner) := ⟨fun s => by
  unfold tokenInitializeAccount3
  iterate 7 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  exact only_bind (NoMint.none _) fun _ _ h1 => only_bind (other_count (count := 2) (instruction_words h1).1 (by decide))
    fun _ _ _ => NoMint.none _⟩

instance (arr keys : Ptr) (maxOi : UInt64) : NoMint (callCreateMarket arr keys maxOi) := ⟨fun s => by
  unfold callCreateMarket
  iterate 34 refine only_bind (NoMint.none _) fun _ _ _ => ?_
  refine only_bind (NoMint.none _) fun _ _ h1 => only_bind (NoMint.none _) fun _ _ l1 => ?_
  obtain rfl := (load8_ok.mp l1).2
  refine only_bind (NoMint.none _) fun _ _ h2 => only_bind (NoMint.none _) fun _ _ h3 => only_bind (NoMint.none _) fun _ _ h4 =>
    only_bind (other_count (count := 4) ?_ (by decide)) fun _ _ _ => NoMint.none _
  rw [UInt64.add_assoc _ 544 32] at h3
  exact (read_kept ((start_kept (lo := 40) h2 (by decide) (by decide)).trans ((part_kept h3 (by decide) (by decide) (by decide)
    (by decide)).trans (signer_kept h4 (by decide) (by decide) (by decide)))) (by decide) (by decide)).trans (instruction_words h1).1⟩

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
    `no_share_outside_execution` these are all instructions but `ExecuteLpRequest`. -/
theorem no_share_by_the_others (arr data program input : UInt64) (portfolio market : AccountView) (s : SvmState) :
    Only NotMint (runIdentity input) s ∧ Only NotMint (graduate arr data program) s ∧
    Only NotMint (reserveMarket arr data program) s ∧ Only NotMint (assertPortfolio portfolio market data) s :=
  ⟨NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s⟩

instance (arr r clock : UInt64) : NoMint (LpExecuted.valued arr r clock) := by no_mint [LpExecuted.valued]

/-! ### The execution of a request -/

section
variable {room : UInt64 → Nat} {s : SvmState} {arr program count : UInt64}

/-- **`ExecuteLpRequest` for a redemption** makes no call that mints. -/
theorem no_share_by_whole_redemption (i : Input s arr 21) (own : Near s program) (stack : 8192 ≤ s.stackSp.toNat)
    (redeems : s.readU8 (role s arr 14 + 88 + Req.kind) ≠ 0) : Only NotMint (executeLpRequest arr program count) s := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  rw [LpRequestSteps.request_split]
  refine only_bind ((quiet _ _).only _) fun ⟨way, r, clock, priced⟩ e op => ?_
  obtain ⟨rfl, us, -, -⟩ := LpRequestSteps.opened_ok op i (by omega) own
  dsimp only
  split
  · refine no_share_by_priced_redemption ?_
    rw [us.byte (near (i.acc 14 (by decide)) (by omega)).2 (by decide)]
    exact redeems
  · exact NoMint.none _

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

/-- The functions that `functionOf` names make no call that mints. -/
theorem no_share_by_function (arr : UInt64) (s : SvmState) : Only NotMint (functionOf x arr) s := by
  unfold functionOf
  split <;> exact NoMint.none s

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
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact no_share_by_function _ _⟩
  | @passing s arr _ _ _ _ _ o _ run _ p =>
    have e := named s arr (by
      have q := List.mem_map_of_mem (f := fun z : UInt8 × Nat × Nat × UInt64 × List UInt64 => z.1) o
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at q ⊢
      rcases q with q | q | q | q | q | q | q <;> simp [q])
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact no_share_by_function _ _⟩
  | @redeeming s arr o run _ p _ =>
    have q : byteArrayRead x.data 0 = 16 := by rcases o with ⟨-, o, -⟩ | ⟨-, o⟩ <;> exact o.op
    have e : handler x s arr = requestRedeem arr x.dataAt x.programAt := by unfold handler; rw [q]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact run, by rw [e]; exact NoMint.none _⟩
  | @settling s arr o a p =>
    have e : handler x s arr = settleLocked arr x.dataAt x.programAt := by unfold handler; rw [o.op]; rfl
    exact .inr ⟨_, _, _, p, by rw [e]; exact a.run, by rw [e]; exact NoMint.none _⟩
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
      exact no_share_by_whole_redemption a.entry.input a.entry.own (by have := a.entry.stack; omega) a.entry.redeems⟩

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
