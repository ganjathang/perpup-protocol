/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  Where the depositors' instructions can create a share: nowhere but in the execution of a deposit, and there not
  while the pool counts no share. A run is said to make no mint call when it behaves the same with every MintTo
  refused. Every theorem is about the function that the program calls, for every state of the memory and for every
  behaviour of the called programs.
-/
import PerpUpG0003.Steps
import PerpUpG0004.Wrapper.LpDispatch
import PerpUpG0004.EmptiedProofs
import PerpUpG0004.CallSends

set_option autoImplicit false

namespace PerpUpG0004.MintProofs

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0004 PerpUpG0004.Wrapper PerpUpG0004.CallSends
open PerpUpG0004.LpSteps (tokenProgram)

/-- No call that can raise the supply of a mint: none to the Token program whose data begin with MintTo (7) or MintToChecked (14),
    however many accounts it names, and none whose data begin with 255, under which later versions of that program accept several
    instructions in one call. Of its other instructions none raises a supply; that is a fact about the Token program and is
    not proved here. -/
def NotMint : Calls := fun m i =>
  ¬ (memReadPubkey m i.progKeyPtr = tokenProgram ∧ (m i.dataPtr = 7 ∨ m i.dataPtr = 14 ∨ m i.dataPtr = 255))

/-- `f` makes no mint call, wherever it is started. -/
class NoMint {α : Type} (f : SolanaM α) : Prop where
  none : ∀ s, Only NotMint f s

instance (priority := low) silent_noMint {α : Type} (f : SolanaM α) [Silent f] : NoMint f := ⟨fun s => (quiet f s).only _⟩

instance bind_noMint {α β : Type} (m : SolanaM α) (f : α → SolanaM β) [a : NoMint m] [b : ∀ x, NoMint (f x)] : NoMint (m >>= f) :=
  ⟨fun s => only_bind (a.none s) fun x t _ => (b x).none t⟩

instance ite_noMint {α : Type} (c : Prop) [Decidable c] (f g : SolanaM α) [a : NoMint f] [b : NoMint g] : NoMint (if c then f else g) := by
  split <;> assumption

/-- Shows that the functions named make no mint call, given that what they call makes none. -/
macro "no_mint" " [" ds:ident,* "]" : tactic =>
  `(tactic| (unfold $[$ds]*; repeat' (first | infer_instance | refine @bind_noMint _ _ _ _ ?_ (fun _ => ?_) | split | dsimp only)))

/-- A call whose data begin with another byte is no mint. -/
theorem other {op : UInt8} (o : op ≠ 7 ∧ op ≠ 14 ∧ op ≠ 255) {m : UInt64 → UInt8} {i : CpiInvocation} (d : m i.dataPtr = op) : NotMint m i :=
  fun ⟨_, z⟩ => z.elim (fun e => o.1 (d.symm.trans e)) fun z => z.elim (fun e => o.2.1 (d.symm.trans e)) fun e => o.2.2 (d.symm.trans e)

/-! ### What each function sends begins with another byte

The programs are Core, the Matcher, the Adapter, the Curve, the System program and the Token program. Only the Token program's calls
matter here, but for these functions the first byte alone decides it, whatever program is called. -/

instance (ctx arr : Ptr) : NoMint (callHandover ctx arr) :=
  ⟨fun _ => handover_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx arr : Ptr) : NoMint (callInitAdapter ctx arr) :=
  ⟨fun _ => init_adapter_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (arr : Ptr) : NoMint (callRecord arr) :=
  ⟨fun _ => record_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (arr : Ptr) : NoMint (callCrank arr) :=
  ⟨fun _ => crank_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx arr : Ptr) : NoMint (callInitPortfolio ctx arr) :=
  ⟨fun _ => init_portfolio_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx arr : Ptr) : NoMint (callBindMatcher ctx arr) :=
  ⟨fun _ => bind_matcher_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx arr : Ptr) : NoMint (closeReceiver ctx arr) :=
  ⟨fun _ => close_receiver_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx arr values : Ptr) : NoMint (callInitMatcher ctx arr values) :=
  ⟨fun _ => init_matcher_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (arr keys : Ptr) (maxOi fee : UInt64) : NoMint (callCreateMarket arr keys maxOi fee) :=
  ⟨fun _ => create_market_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (ctx : Ptr) (target source : AccountView) (amount : UInt64) : NoMint (callDeposit ctx target source 6 amount) :=
  ⟨fun _ => deposit_sends fun _ _ _ _ _ _ _ _ _ _ => other (by decide)⟩
instance (ctx : Ptr) (target source : AccountView) (amount : UInt64) : NoMint (callDeposit ctx target source 24 amount) :=
  ⟨fun _ => deposit_sends fun _ _ _ _ _ _ _ _ _ _ => other (by decide)⟩
instance (block tokens amount : UInt64) : NoMint (moveCollateral block tokens 6 amount) :=
  ⟨fun _ => collateral_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (block : UInt64) : NoMint (callRefresh block) :=
  ⟨fun _ => refresh_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (block place : UInt64) : NoMint (claimResolved block place) :=
  ⟨fun _ => claim_resolved_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (block amount : UInt64) : NoMint (claimReward block amount) :=
  ⟨fun _ => claim_reward_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (block amount : UInt64) : NoMint (withdrawBuffer block amount) :=
  ⟨fun _ => withdraw_buffer_sends fun _ _ _ _ _ _ => other (by decide)⟩
/-- Burn (8) is not MintTo (7): the one call of the two that changes shares. -/
instance (block tokens amount : UInt64) : NoMint (changeShares block tokens 8 amount) :=
  ⟨fun _ => shares_sends fun _ _ _ _ _ _ => other (by decide)⟩
instance (system target size seeds : UInt64) : NoMint (allocateSigned system target size seeds) :=
  ⟨fun _ => allocate_sends fun _ _ _ _ => other (by decide)⟩
instance (system target owner seeds : UInt64) : NoMint (assignSigned system target owner seeds) :=
  ⟨fun _ => assign_sends fun _ _ _ _ => other (by decide)⟩
instance (system source dest amount : UInt64) : NoMint (systemTransfer system source dest amount) :=
  ⟨fun _ => system_transfer_sends fun _ _ _ _ => other (by decide)⟩
instance (token account mint owner : UInt64) : NoMint (tokenInitializeAccount3 token account mint owner) :=
  ⟨fun _ => initialize_sends fun _ _ _ _ => other (by decide)⟩
instance (token account mint authority amount : UInt64) : NoMint (tokenBurn token account mint authority amount) :=
  ⟨fun _ => burn_sends fun _ _ _ _ => other (by decide)⟩
instance (token source dest pool args : UInt64) : NoMint (transferSigned token source dest pool args) :=
  ⟨fun _ => transfer_signed_sends fun _ _ _ _ => other (by decide)⟩
instance (token source mint dest authority amount : UInt64) (decimals : UInt8) : NoMint (tokenTransferChecked token source mint dest authority amount decimals) :=
  ⟨fun _ => transfer_sends fun _ _ _ _ => other (by decide)⟩

/-! ### Up the call graph: what calls only these makes no mint call either -/

instance (a : AccountView) : NoMint (Wrapper.requireWritable a) := by no_mint [Wrapper.requireWritable]
instance (s n program target : UInt64) : NoMint (seedsDiff s n program target) := by no_mint [seedsDiff]
instance (pool : AccountView) (program : Ptr) : NoMint (lpPool pool program) := by no_mint [lpPool]
instance (a : AccountView) (key : Ptr) (err : UInt64) : NoMint (requireKey a key err) := by no_mint [requireKey]
instance (block p : Ptr) : NoMint (marketBindings block p) := by no_mint [marketBindings]
instance (packed key program target : UInt64) : NoMint (addressDiff packed key program target) := by no_mint [addressDiff]
instance (p : Ptr) (w0 w1 w2 w3 : UInt64) : NoMint (keyIs p w0 w1 w2 w3) := by no_mint [keyIs]
instance (a : AccountView) : NoMint (requireQuoteMint a) := by no_mint [requireQuoteMint]
instance (a : AccountView) : NoMint (requireTokenProgram a) := by no_mint [requireTokenProgram]
instance (a : AccountView) : NoMint (requireCore a) := by no_mint [requireCore]
instance (block p program : Ptr) : NoMint (paymentBindings block p program) := by no_mint [paymentBindings]
instance (a : AccountView) : NoMint (ownedByCore a) := by no_mint [ownedByCore]
instance (market : AccountView) (p : Ptr) : NoMint (marketStatus market p) := by no_mint [marketStatus]
instance (market : AccountView) (p : Ptr) : NoMint (knownMarket market p) := by no_mint [knownMarket]
instance (arr : Ptr) (i : UInt64) : NoMint (dataAt arr i) := by no_mint [dataAt]
instance (a mint : AccountView) : NoMint (holdsMint a mint) := by no_mint [holdsMint]
instance (a : AccountView) : NoMint (initialised a) := by no_mint [initialised]
instance (a mint : AccountView) (owner : Ptr) : NoMint (tokensOf a mint owner) := by no_mint [tokensOf]
instance (block : Ptr) : NoMint (checkFeeAccounts block) := by no_mint [checkFeeAccounts]
instance (field : Ptr) (amount : UInt64) : NoMint (raise field amount) := by no_mint [raise]
instance (p : Ptr) (amount : UInt64) : NoMint (creditTreasury p amount) := by no_mint [creditTreasury]
instance (a : AccountView) : NoMint (balance a) := by no_mint [balance]
instance (entryPtr info : UInt64) (a : AccountView) (writable signer : UInt8) : NoMint (entry entryPtr info a writable signer) := by no_mint [entry]
instance (block : Ptr) (reward : UInt64) : NoMint (collectReward block reward) := by no_mint [collectReward]
instance (portfolio : AccountView) : NoMint (capital portfolio) := by no_mint [capital]
instance (block : Ptr) (amount : UInt64) : NoMint (depositEscrowed block amount) := by no_mint [depositEscrowed]
instance (block p : Ptr) (reward : UInt64) : NoMint (splitReward block p reward) := by no_mint [splitReward]
instance (block : Ptr) (status : UInt64) : NoMint (takeBuffer block status) := by no_mint [takeBuffer]
instance (block p : Ptr) : NoMint (settleFees block p) := by no_mint [settleFees]
instance (arr program : Ptr) : NoMint (settleFeesAlone arr program) := by no_mint [settleFeesAlone]
instance (a mint : AccountView) (owner : Ptr) : NoMint (usable a mint owner) := by no_mint [usable]
instance (dest quote : AccountView) : NoMint (requireTreasury dest quote) := by no_mint [requireTreasury]
instance (field : Ptr) (amount : UInt64) : NoMint (lower field amount) := by no_mint [lower]
instance (arr program : Ptr) : NoMint (claimFees arr program) := by no_mint [claimFees]
instance (a : AccountView) : NoMint (requireSigned a) := by no_mint [requireSigned]
instance (arr : Ptr) : NoMint (checkAsker arr) := by no_mint [checkAsker]
instance (p : Ptr) : NoMint (systemKey p) := by no_mint [systemKey]
instance (a : AccountView) : NoMint (requireSystem a) := by no_mint [requireSystem]
instance (a : AccountView) : NoMint (undelegated a) := by no_mint [undelegated]
instance (arr data p : Ptr) : NoMint (checkDeposit arr data p) := by no_mint [checkDeposit]
instance (clock : Ptr) : NoMint (readClock clock) := by no_mint [readClock]
instance (ask : Ptr) : NoMint (askTime ask) := by no_mint [askTime]
instance (ask arr data program : Ptr) : NoMint (startAsk ask arr data program) := by no_mint [startAsk]
instance (s pool user : Ptr) (nonce : UInt32) : NoMint (requestSeeds s pool user nonce) := by no_mint [requestSeeds]
instance (s n program : UInt64) (target : AccountView) (err : UInt64) : NoMint (canonicalBump s n program target err) := by no_mint [canonicalBump]
instance (a : AccountView) : NoMint (absent a) := by no_mint [absent]
instance (ask : Ptr) : NoMint (checkNewRequest ask) := by no_mint [checkNewRequest]
instance (target : AccountView) (fund : UInt64) : NoMint (requireFunded target fund) := by no_mint [requireFunded]
instance (s n : UInt64) (bump : UInt8) : NoMint (recordSigner s n bump) := by no_mint [recordSigner]
instance (payer target system : AccountView) (fund : UInt64) : NoMint (fundAddress payer target system fund) := by no_mint [fundAddress]
instance (payer system target : AccountView) (program fund size seeds : UInt64) : NoMint (createRecord payer system target program fund size seeds) := by no_mint [createRecord]
instance (ask : Ptr) : NoMint (createRequest ask) := by no_mint [createRequest]
instance (ask : Ptr) : NoMint (writeRequest ask) := by no_mint [writeRequest]
instance (arr data program : Ptr) : NoMint (requestDeposit arr data program) := by no_mint [requestDeposit]
instance (a : AccountView) (owner : Ptr) : NoMint (quoteAccountOf a owner) := by no_mint [quoteAccountOf]
instance (arr data p : Ptr) : NoMint (checkRedeem arr data p) := by no_mint [checkRedeem]
instance (s pool holder : Ptr) (number : UInt32) : NoMint (lotSeeds s pool holder number) := by no_mint [lotSeeds]
instance (ask : Ptr) (lot : AccountView) : NoMint (checkNewLot ask lot) := by no_mint [checkNewLot]
instance (rentBase rentPerByte size : UInt64) : NoMint (fundTarget rentBase rentPerByte size) := by no_mint [fundTarget]
instance (data : Ptr) : NoMint (redeemFund data) := by no_mint [redeemFund]
instance (data : Ptr) : NoMint (lotFund data) := by no_mint [lotFund]
instance (arr way : Ptr) (lock : UInt64) : NoMint (lockShares arr way lock) := by no_mint [lockShares]
instance (ask p : Ptr) (lot : AccountView) (fund : UInt64) (bump : UInt8) : NoMint (reserveLot ask p lot fund bump) := by no_mint [reserveLot]
instance (ask p data : Ptr) (lot : AccountView) : NoMint (openWithLot ask p data lot) := by no_mint [openWithLot]
instance (ask p data : Ptr) : NoMint (openWithoutLot ask p data) := by no_mint [openWithoutLot]
instance (arr data program : Ptr) : NoMint (requestRedeem arr data program) := by no_mint [requestRedeem]
instance (dest mint : AccountView) : NoMint (requireDestinationWritable dest mint) := by no_mint [requireDestinationWritable]
instance (arr p : Ptr) : NoMint (collectAccounts arr p) := by no_mint [collectAccounts]
instance (s n program : UInt64) (target : AccountView) (err : UInt64) : NoMint (requireStored s n program target err) := by no_mint [requireStored]
instance (a pool : AccountView) (program : Ptr) : NoMint (lpRequest a pool program) := by no_mint [lpRequest]
instance (dest mint : AccountView) (owner : Ptr) (owed : UInt64) : NoMint (checkComponent dest mint owner owed) := by no_mint [checkComponent]
instance (token source dest pool : AccountView) (args : Ptr) : NoMint (payFromEscrow token source dest pool args) := by no_mint [payFromEscrow]
instance (arr : Ptr) (escrow dest mint amount : UInt64) : NoMint (payComponent arr escrow dest mint amount) := by no_mint [payComponent]
instance (p : Ptr) : NoMint (clearKey p) := by no_mint [clearKey]
instance (a dest : AccountView) : NoMint (giveBack a dest) := by no_mint [giveBack]
instance (a dest : AccountView) : NoMint (closeRequest a dest) := by no_mint [closeRequest]
instance (arr program : Ptr) : NoMint (collectRequest arr program) := by no_mint [collectRequest]
instance (lot pool holder : AccountView) (program : Ptr) : NoMint (recordedLot lot pool holder program) := by no_mint [recordedLot]
instance (d e : Ptr) : NoMint (Wrapper.lotDue d e) := by no_mint [Wrapper.lotDue]
instance (s pool : Ptr) (epoch : UInt64) : NoMint (epochEndSeeds s pool epoch) := by no_mint [epochEndSeeds]
instance (epochEnd pool : AccountView) (program : Ptr) (epoch : UInt64) : NoMint (settledEpoch epochEnd pool program epoch) := by no_mint [settledEpoch]
instance (a dest : AccountView) : NoMint (closeLot a dest) := by no_mint [closeLot]
instance (arr program : Ptr) : NoMint (collectLocked arr program) := by no_mint [collectLocked]
instance (way : Ptr) (dest mint : AccountView) (amount : UInt64) : NoMint (owedTo way dest mint amount) := by no_mint [owedTo]
instance (way : Ptr) (owedQuote owedShares : UInt64) : NoMint (recordEnd way owedQuote owedShares) := by no_mint [recordEnd]
instance (way : Ptr) (escrow dest mint : AccountView) (amount : UInt64) : NoMint (payAsset way escrow dest mint amount) := by no_mint [payAsset]
instance (way : Ptr) : NoMint (closeEnded way) := by no_mint [closeEnded]
instance (way : Ptr) (escrow dest mint : AccountView) : NoMint (giveAssetBack way escrow dest mint) := by no_mint [giveAssetBack]
instance (arr way r : Ptr) : NoMint (returnAsset arr way r) := by no_mint [returnAsset]
instance (terms : Ptr) (trial : UInt64) : NoMint (productFits terms trial) := by no_mint [productFits]
theorem search_noMint (terms : Ptr) (n : Nat) : ∀ low high : UInt64, high.toNat - low.toNat = n → NoMint (searchQuotient terms low high) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro low high e
    rw [searchQuotient]
    split
    · rename_i h
      refine @bind_noMint _ _ _ _ inferInstance (fun _ => ?_)
      split
      · exact ih _ (e ▸ search_up h) _ _ rfl
      · exact ih _ (e ▸ search_down h) _ _ rfl
    · infer_instance

instance (terms : Ptr) (low high : UInt64) : NoMint (searchQuotient terms low high) := search_noMint terms _ low high rfl
instance (shares ordinary total equity available : UInt64) : NoMint (payableShares shares ordinary total equity available) := by no_mint [payableShares]
instance (mint : AccountView) : NoMint (supply mint) := by no_mint [supply]
instance (arr program count : UInt64) : NoMint (checkCancelAccounts arr program count) := by no_mint [checkCancelAccounts]
instance (r : Ptr) : NoMint (hasLot r) := by no_mint [hasLot]
instance (arr p r : Ptr) : NoMint (checkCancelAsset arr p r) := by no_mint [checkCancelAsset]
instance (lot pool : AccountView) (r program : Ptr) : NoMint (reservedLot lot pool r program) := by no_mint [reservedLot]
instance (a : AccountView) (size magic : UInt64) : NoMint (feedRecord a size magic) := by no_mint [feedRecord]
instance (f clock : Ptr) : NoMint (publicationInterrupted f clock) := by no_mint [publicationInterrupted]
instance (e f r : Ptr) : NoMint (roundExists e f r) := by no_mint [roundExists]
instance (f clock : Ptr) : NoMint (limitIsArmed f clock) := by no_mint [limitIsArmed]
instance (arr r : Ptr) (byOwner : Bool) : NoMint (checkCancellation arr r byOwner) := by no_mint [checkCancellation]
instance (arr way r : Ptr) (byOwner : Bool) : NoMint (returnCancelled arr way r byOwner) := by no_mint [returnCancelled]
instance (arr program count : UInt64) : NoMint (cancelLpRequest arr program count) := by no_mint [cancelLpRequest]
instance (block : Ptr) : NoMint (blockWritable block) := by no_mint [blockWritable]
instance (block p program : Ptr) : NoMint (blockBindings block p program) := by no_mint [blockBindings]
instance (arr program : Ptr) : NoMint (checkSettleAccounts arr program) := by no_mint [checkSettleAccounts]
instance (arr p program : Ptr) : NoMint (checkEpochEnd arr p program) := by no_mint [checkEpochEnd]
instance (leg key : Ptr) (index found : UInt64) : NoMint (seePlace leg key index found) := by no_mint [seePlace]
instance (block : Ptr) : NoMint (poolPlace block) := by no_mint [poolPlace]
instance (block : Ptr) : NoMint (claimPool block) := by no_mint [claimPool]
instance (market : AccountView) (p : Ptr) : NoMint (marketSwept market p) := by no_mint [marketSwept]
instance (block : Ptr) (place : UInt64) : NoMint (legAt block place) := by no_mint [legAt]
instance (block : Ptr) : NoMint (holdsPosition block) := by no_mint [holdsPosition]
instance (price mintRef : AccountView) (clock : Ptr) : NoMint (evidenceUsable price mintRef clock) := by no_mint [evidenceUsable]
instance (block clock : Ptr) (status : UInt64) (priced : Bool) : NoMint (checkValuation block clock status priced) := by no_mint [checkValuation]
instance (block : Ptr) (status : UInt64) : NoMint (refreshPool block status) := by no_mint [refreshPool]
instance (block p : Ptr) : NoMint (prepareSettlement block p) := by no_mint [prepareSettlement]
instance (a b : UInt64) : NoMint (sum64 a b) := by no_mint [sum64]
instance (block : Ptr) : NoMint (pendingProfit block) := by no_mint [pendingProfit]
instance (market : AccountView) (p : Ptr) : NoMint (poolBuffer market p) := by no_mint [poolBuffer]
instance (block v : Ptr) : NoMint (readValues block v) := by no_mint [readValues]
instance (v : Ptr) : NoMint (cohortPayment v) := by no_mint [cohortPayment]
instance (arr program : Ptr) (bump : UInt8) (fund pay : UInt64) : NoMint (writeEpochEnd arr program bump fund pay) := by no_mint [writeEpochEnd]
instance (arr data program : Ptr) : NoMint (checkRedeemer arr data program) := by no_mint [checkRedeemer]
instance (data v : Ptr) : NoMint (terminalPayment data v) := by no_mint [terminalPayment]
instance (block p : Ptr) : NoMint (requireOwnerless block p) := by no_mint [requireOwnerless]
instance (arr program count : UInt64) : NoMint (checkExecution arr program count) := by no_mint [checkExecution]
instance (arr r clock : Ptr) : NoMint (pricesRequest arr r clock) := by no_mint [pricesRequest]
instance (market : AccountView) (slot : UInt64) : NoMint (overdue market slot) := by no_mint [overdue]

/-! ### No share is created, path by path -/

/-- **Seven of the depositors' instructions make no mint call**, whatever the accounts hold and wherever they are started. -/
theorem no_share_outside_execution (arr data program count : UInt64) (s : SvmState) :
    Only NotMint (requestDeposit arr data program) s ∧ Only NotMint (requestRedeem arr data program) s ∧
    Only NotMint (cancelLpRequest arr program count) s ∧ Only NotMint (collectRequest arr program) s ∧
    Only NotMint (collectLocked arr program) s ∧ Only NotMint (settleFeesAlone arr program) s ∧
    Only NotMint (claimFees arr program) s :=
  ⟨NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s, NoMint.none s⟩

/-- A request that is returned makes no mint call. -/
theorem no_share_by_return (arr way r : UInt64) (s : SvmState) : Only NotMint (returnAsset arr way r) s := NoMint.none s

/-! ### The execution of a deposit -/

/-- **A deposit executed while the pool counts no share makes no mint call.** `v` holds the values that the
    execution read. -/
theorem no_share_by_deposit {arr way r v : UInt64} {s : SvmState} (zero : s.readU64 (v + PoolVal.total) = 0) :
    Only NotMint (executeDeposit arr way r v) s := by
  unfold executeDeposit
  refine only_bind (NoMint.none _) fun amount s1 h1 => ?_
  obtain ⟨-, x1⟩ := load64_ok.mp h1
  rw [x1]
  refine only_bind (NoMint.none _) fun total s2 h2 => ?_
  obtain ⟨e2, x2⟩ := load64_ok.mp h2
  rw [x2]
  refine only_bind (NoMint.none _) fun equity s3 h3 => ?_
  obtain ⟨-, x3⟩ := load64_ok.mp h3
  rw [x3]
  refine only_bind (NoMint.none _) fun profit s4 h4 => ?_
  obtain ⟨-, x4⟩ := load64_ok.mp h4
  rw [x4]
  refine only_bind (NoMint.none _) fun buffer s5 h5 => ?_
  obtain ⟨-, x5⟩ := load64_ok.mp h5
  rw [x5]
  refine only_bind (NoMint.none _) fun least s6 _ => ?_
  rw [show total = 0 from e2.trans zero, EmptiedProofs.nothing_deposited]
  exact (inferInstance : NoMint (returnAsset arr way r)).none s6

end PerpUpG0004.MintProofs
