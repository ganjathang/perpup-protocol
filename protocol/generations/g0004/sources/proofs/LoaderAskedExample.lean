/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The premises of the theorems that a request for a redemption and its cancellation are accepted can all hold at once: one instruction
  of each kind is written out with all its accounts, and every premise is proved of it. The market is Active. They are two separate
  examples: a request for 10 of 40 shares, and the cancellation of a request that has waited for 1500 slots. The second does not
  begin with the state that the first leaves. The accounts hold the fields that the two instructions read and zeros elsewhere: they
  show that the premises do not contradict each other, not that a pool comes into this state. With the System program and the Token program of the runtime model nothing is left to
  assume: the program accepts both instructions.
-/
import PerpUpG0004.LoaderAsked
import PerpUpG0004.LoaderCancelled
import PerpUpG0004.LoaderExample

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Loader.Wrapper.Example

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Wrapper PerpUpG0004.Loader.Example
open PerpUpG0004.LpAccounts (role nameOf)
open PerpUpG0004.LpPoolBlock (coreProgram)
open PerpUpG0004.LpRequestSteps (IsRequest)
open PerpUpG0004.MarketUse (seeds)
open PerpUpG0004.LpSteps PerpUpG0004.LpAsked PerpUpG0004.TokenTakes PerpUpG0004.RedeemChecks PerpUpG0004.RequestAccepts
open PerpUpG0004.CancelGoes PerpUpG0004.CancelAccepts PerpUpG0004.AddressGoes

/-- A statement about numbers and bytes that are written out. -/
local macro "sure" : tactic => `(tactic| decide +kernel)

/-! ### The accounts -/

def program : Pubkey := ⟨7, 7, 7, 7⟩
def holder : Pubkey := ⟨1, 1, 1, 1⟩
def shareMint : Pubkey := ⟨2, 2, 2, 2⟩
def holderShares : Pubkey := ⟨3, 3, 3, 3⟩
def shareEscrow : Pubkey := ⟨5, 5, 5, 5⟩
def holderQuote : Pubkey := ⟨6, 6, 6, 6⟩
def market : Pubkey := ⟨8, 8, 8, 8⟩
def feed : Pubkey := ⟨9, 9, 9, 9⟩
def curve : Pubkey := ⟨6, 0, 0, 0⟩
/-- The address of the pool, from its curve, epoch 0 and bump 255, and that of the holder's request with number 4. -/
def pool : Pubkey := ⟨7780027340180112069, 14549669480486041920, 5860875609560383317, 11717198195295286655⟩
def request : Pubkey := ⟨5986169834389474112, 502820592507944105, 17413886684356682511, 6795011136559443784⟩

/-- The pool, with the shares for which requests wait. -/
def poolAt (waiting : UInt64) : ChainAcct :=
  ⟨pool, program, 5345280, record 640 [(0, u64ToLeBytes poolMagic), (8, [255]), (48, pubkeyToBytes curve), (80, pubkeyToBytes shareMint),
    (112, pubkeyToBytes market), (240, pubkeyToBytes feed), (400, pubkeyToBytes shareEscrow), (464, u64ToLeBytes 5), (568, u64ToLeBytes waiting)], false⟩
/-- Core's market number 5, which is Active. -/
def marketAt : ChainAcct :=
  ⟨market, coreProgram, 4064640, record 456 [(0, u32ToLeBytes marketMagic), (8, u64ToLeBytes 5), (16, pubkeyToBytes ⟨DEX_0, DEX_1, DEX_2, DEX_3⟩)], false⟩
def systemAt (key : Pubkey) (lamports : UInt64) : ChainAcct := ⟨key, ⟨0, 0, 0, 0⟩, lamports, .empty, false⟩
def nativeAt (key : Pubkey) : ChainAcct := ⟨key, ⟨0, 0, 0, 0⟩, 1, .empty, true⟩

/-- **The request**: 10 shares, for any amount, with 2,000,000 lamports for the new account. -/
def asking : Instr where
  chain := chainOf [systemAt holder 1000000000, poolAt 0, marketAt, tokens shareEscrow shareMint pool 0, tokens holderShares shareMint holder 40000000,
    tokens holderQuote quoteMint holder 0, coin shareMint 400000000, nativeAt tokenProgram, nativeAt ⟨0, 0, 0, 0⟩] 500 1700000000
  metas := [⟨holder, true⟩, ⟨pool, true⟩, ⟨market, false⟩, ⟨shareEscrow, true⟩, ⟨request, true⟩, ⟨holderShares, true⟩, ⟨holderQuote, false⟩,
    ⟨shareMint, false⟩, ⟨tokenProgram, false⟩, ⟨⟨0, 0, 0, 0⟩, false⟩]
  signers := [holder]
  data := record 38 [(0, [16]), (1, u64ToLeBytes 10000000), (18, [4]), (30, u64ToLeBytes 2000000)]
  program := program
  answers := defaultCpiHandler

/-- A request that waits, for the second example. -/
def requestAt : ChainAcct :=
  ⟨request, program, 2338560, record 208 [(0, u64ToLeBytes requestMagic), (8, [255, 1, 0, 0, 4]), (16, pubkeyToBytes pool), (48, pubkeyToBytes holder),
    (80, pubkeyToBytes holderQuote), (112, pubkeyToBytes holderShares), (144, u64ToLeBytes 10000000), (160, u64ToLeBytes 500),
    (168, u64ToLeBytes 1700000000)], false⟩

/-- **The cancellation** of a request made 1500 slots before. The price account shows no round. -/
def cancelling_ : Instr where
  chain := chainOf [systemAt holder 1000000000, poolAt 10000000, marketAt, ⟨feed, ⟨4, 4, 4, 4⟩, 3006720, record 304 [], false⟩, requestAt,
    tokens shareEscrow shareMint pool 10000000, tokens holderShares shareMint holder 30000000, coin shareMint 400000000,
    nativeAt tokenProgram] 2000 1700000600
  metas := [⟨holder, true⟩, ⟨pool, true⟩, ⟨market, false⟩, ⟨feed, false⟩, ⟨request, true⟩, ⟨holder, true⟩, ⟨shareEscrow, true⟩, ⟨holderShares, true⟩,
    ⟨shareMint, false⟩, ⟨tokenProgram, false⟩]
  signers := [holder]
  data := record 1 [(0, [22])]
  program := program
  answers := defaultCpiHandler

theorem small_asking : asking.Small := ⟨by sure, by sure, by sure⟩
theorem small_cancelling : cancelling_.Small := ⟨by sure, by sure, by sure⟩

theorem pool_lies : pdaDerive (seeds poolTag curve [0, 0] ++ [255]) (pubkeyToBytes program) = pubkeyToBytes pool := lies_at (by sure)
theorem request_first : createProgramAddress (seeds requestTag pool (pubkeyToBytes holder ++ u32ToLeBytes 4) ++ [255]) program = request := by sure

variable {s : SvmState} {arr p : UInt64}

/-! ### The request -/

theorem redeemable_met (h : ∀ i : UInt64, i.toNat < 10 → Shows asking s (role s arr i) i.toNat) (own : readPubkey s p = program) {data : UInt64}
    (amount : s.readU64 (data + 1) = 10000000) (nonce : s.readU32 (data + 18) = 4) (now : s.unixTimestamp = 1700000000) : Redeemable s arr data p 255 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have k0 : nameOf s arr 0 = holder := key_is h0 (by sure)
  have k1 : nameOf s arr 1 = pool := key_is h1 (by sure)
  have k7 : nameOf s arr 7 = shareMint := key_is h7 (by sure)
  refine {
    signs := h0.signer.mpr (by sure)
    writes := fun j m => ?_
    pool := ⟨(owner_is h1 (by sure)).trans own.symm, size_is h1 (by sure), word_first h1 (by sure)⟩
    place := ?_
    market := (key_is h2 (v := market) (by sure)).trans (name_is h1 (by sure)).symm
    escrow := (key_is h3 (v := shareEscrow) (by sure)).trans (name_is h1 (by sure)).symm
    mint := k7.trans (name_is h1 (by sure)).symm
    token := key_is (h 8 (by decide)) (by sure)
    system := key_is (h 9 (by decide)) (by sure)
    some := by rw [amount]; decide
    active := ⟨owner_is h2 (by sure), size_is h2 (by sure), half_first h2 (by sure), name_is h2 (by sure),
      (quad_is h2 (v := 5) (by sure)).trans (quad_is h1 (by sure)).symm, byte_is h2 (by sure)⟩
    shares := by
      rw [k7, k0]; exact ⟨owner_is h5 (by sure), size_is h5 (by sure), name_first h5 (by sure), name_is h5 (by sure), byte_is h5 (by sure)⟩
    free := half_is h5 (by sure)
    closes := half_is h5 (by sure)
    quote := by rw [k0]; exact ⟨owner_is h6 (by sure), size_is h6 (by sure), name_first h6 (by sure), name_is h6 (by sure), byte_is h6 (by sure)⟩
    clock := by rw [now]; decide
    canonical := ?_
    unused := ⟨size_is h4 (by sure), owner_is h4 (by sure)⟩ }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact h0.writable.mpr (by sure)
    · exact h1.writable.mpr (by sure)
    · exact h3.writable.mpr (by sure)
    · exact h4.writable.mpr (by sure)
    · exact h5.writable.mpr (by sure)
  · unfold PoolPlace
    rw [name_is h1 (o := Pool.curve) (v := curve) (by sure), pair_is h1 (o := Pool.epoch) (v := 0) (w := 0) (by sure),
      byte_is h1 (o := Pool.bump) (v := 255) (by sure), own, key_is h1 (v := pool) (by sure)]
    exact pool_lies
  · unfold Canonical
    rw [key_is h1 (v := pool) (by sure), key_is h0 (v := holder) (by sure), own, key_is h4 (v := request) (by sure), nonce]
    exact found_first request_first (by sure)

theorem fundable_met (h : ∀ i : UInt64, i.toNat < 10 → Shows asking s (role s arr i) i.toNat) {data : UInt64}
    (amount : s.readU64 (data + 1) = 10000000) (fund : s.readU64 (data + 30) = 2000000) : Fundable s arr data := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h7 := h 7 (by decide)
  have k1 : nameOf s arr 1 = pool := key_is h1 (by sure)
  have k7 : nameOf s arr 7 = shareMint := key_is h7 (by sure)
  have b3 : held s (role s arr 3) = 0 := congrArg UInt64.toNat (quad_is h3 (o := 64) (v := 0) (by sure))
  have b5 : held s (role s arr 5) = 40000000 := congrArg UInt64.toNat (quad_is h5 (o := 64) (v := 40000000) (by sure))
  have z : s.readU64 (role s arr 0 + 80) = 0 := size_is h0 (by sure)
  exact {
    counted := by rw [quad_is h1 (o := Pool.pendingRedeemShares) (v := 0) (by sure), amount]; decide
    mint := ⟨owner_is h7 (by sure), size_is h7 (by sure), byte_is h7 (by sure), byte_is h7 (by sure)⟩
    enough := by rw [amount, b5]; decide
    plain := half_is h5 (by sure)
    escrow := by
      rw [k7, k1]; exact ⟨owner_is h3 (by sure), size_is h3 (by sure), name_first h3 (by sure), name_is h3 (by sure), byte_is h3 (by sure)⟩
    plain' := half_is h3 (by sure)
    wallet := by rw [z]; decide
    fits := by rw [amount, b3]; decide
    funded := .inr (by rw [fund]; decide)
    pays := fun _ => ⟨z, owner_is h0 (by sure), by rw [fund, h4.lamports, h0.lamports]; sure⟩ }

/-- **All premises of `request_goes_through` hold of the request above.** -/
theorem asking_met : Asks asking 255 where
  op := by sure
  size := by sure
  flags := by sure
  all := rfl
  different := show ∀ i < 10, ∀ j < i, asking.key j ≠ asking.key i by sure
  checked s arr L := by
    have h : ∀ i : UInt64, i.toNat < 10 → Shows asking s (role s arr i) i.toNat := fun i l => L.shows i l
    have amount : s.readU64 (asking.dataAt + 1) = 10000000 := (L.keeps.data_word small_asking (o := 1) (by sure)).trans (by sure)
    have nonce : s.readU32 (asking.dataAt + 18) = 4 := (L.keeps.data_quad small_asking (o := 18) (by sure)).trans (by sure)
    have fund : s.readU64 (asking.dataAt + 30) = 2000000 := (L.keeps.data_word small_asking (o := 30) (by sure)).trans (by sure)
    exact ⟨redeemable_met h L.id amount nonce (by rw [L.keeps.rest]; rfl), fundable_met h amount fund⟩
  data := by sure

/-! ### The cancellation -/

theorem cancellable_met (h : ∀ i : UInt64, i.toNat < 10 → Shows cancelling_ s (role s arr i) i.toNat) (own : readPubkey s p = program)
    (slot : s.slot = 2000) (now : s.unixTimestamp = 1700000600) : Cancellable s arr p := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  have user : readPubkey s (role s arr 4 + 88 + Req.user) = holder := name_is h4 (by sure)
  refine {
    signs := h0.signer.mpr (by sure)
    writes := fun j m => ?_
    pool := ⟨(owner_is h1 (by sure)).trans own.symm, size_is h1 (by sure), word_first h1 (by sure)⟩
    place := ?_
    market := (key_is h2 (v := market) (by sure)).trans (name_is h1 (by sure)).symm
    feed := (key_is h3 (v := feed) (by sure)).trans (name_is h1 (by sure)).symm
    token := key_is (h 9 (by decide)) (by sure)
    request := ⟨(owner_is h4 (by sure)).trans own.symm, size_is h4 (by sure), word_first h4 (by sure),
      (name_is h4 (v := pool) (by sure)).trans (key_is h1 (by sure)).symm, Nat.le_of_eq (congrArg UInt8.toNat (byte_is h4 (v := 1) (by sure))),
      .inl (byte_is h4 (by sure))⟩
    lies := ?_
    time := by rw [quad_is h4 (o := Req.requestTime) (v := 1700000000) (by sure)]; decide
    pending := byte_is h4 (by sure)
    redemption := byte_is h4 (by sure)
    owner := (key_is h0 (v := holder) (by sure)).trans user.symm
    user := (key_is h5 (v := holder) (by sure)).trans user.symm
    escrow := (key_is h6 (v := shareEscrow) (by sure)).trans (name_is h1 (by sure)).symm
    mint := (key_is h8 (v := shareMint) (by sure)).trans (name_is h1 (by sure)).symm
    known := fun _ => ⟨by rw [size_is h2 (v := marketSize) (by sure)]; decide, .inr ⟨half_first h2 (by sure), size_is h2 (by sure), by
      rw [byte_is h2 (o := Mkt.status) (v := 0) (by sure)]; decide⟩⟩
    waited := .inr (.inl (by rw [quad_is h4 (o := Req.requestSlot) (v := 500) (by sure), slot]; decide))
    clock := by rw [now]; decide }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact h1.writable.mpr (by sure)
    · exact h4.writable.mpr (by sure)
    · exact h5.writable.mpr (by sure)
    · exact h6.writable.mpr (by sure)
    · exact h7.writable.mpr (by sure)
  · unfold PoolPlace
    rw [name_is h1 (o := Pool.curve) (v := curve) (by sure), pair_is h1 (o := Pool.epoch) (v := 0) (w := 0) (by sure),
      byte_is h1 (o := Pool.bump) (v := 255) (by sure), own, key_is h1 (v := pool) (by sure)]
    exact pool_lies
  · unfold RequestPlace
    rw [key_is h1 (v := pool) (by sure), user, half_is h4 (o := Req.nonce) (v := 4) (by sure), byte_is h4 (o := Req.bump) (v := 255) (by sure), own, key_is h4 (v := request) (by sure)]
    exact lies_at request_first

theorem returnable_met (h : ∀ i : UInt64, i.toNat < 10 → Shows cancelling_ s (role s arr i) i.toNat) : Returnable s arr 10000000 := by
  have h1 := h 1 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide); have h8 := h 8 (by decide)
  have k0 : nameOf s arr 0 = holder := key_is (h 0 (by decide)) (by sure)
  have k1 : nameOf s arr 1 = pool := key_is h1 (by sure)
  have k8 : nameOf s arr 8 = shareMint := key_is h8 (by sure)
  have b6 : held s (role s arr 6) = 10000000 := congrArg UInt64.toNat (quad_is h6 (o := 64) (v := 10000000) (by sure))
  have b7 : held s (role s arr 7) = 30000000 := congrArg UInt64.toNat (quad_is h7 (o := 64) (v := 30000000) (by sure))
  exact {
    amount_ := (quad_is h4 (by sure)).symm
    counted := by rw [quad_is h1 (o := Pool.pendingRedeemShares) (v := 10000000) (by sure)]; decide
    escrow := by
      rw [k8, k1]; exact ⟨owner_is h6 (by sure), size_is h6 (by sure), name_first h6 (by sure), name_is h6 (by sure), byte_is h6 (by sure)⟩
    plain := half_is h6 (by sure)
    free := half_is h6 (by sure)
    holds := by rw [b6]; decide
    mint := ⟨owner_is h8 (by sure), size_is h8 (by sure), byte_is h8 (by sure), byte_is h8 (by sure)⟩
    dest := by
      rw [k8, k0]; exact ⟨owner_is h7 (by sure), size_is h7 (by sure), name_first h7 (by sure), name_is h7 (by sure), byte_is h7 (by sure)⟩
    plain' := half_is h7 (by sure)
    fits := by rw [b7]; decide
    lamports := by rw [h4.lamports, h5.lamports]; sure }

/-- **All premises of `cancel_goes_through` hold of the cancellation above.** -/
theorem cancelling_met : Cancels cancelling_ 10000000 where
  op := by sure
  size := by sure
  all := rfl
  pairs i l := by
    have all : ∀ k < 10, (∀ j < k, cancelling_.key j ≠ cancelling_.key k) ∨ ((twin cancelAliases (UInt64.ofNat k)).toNat < k ∧
      (∀ j < (twin cancelAliases (UInt64.ofNat k)).toNat, cancelling_.key j ≠ cancelling_.key (twin cancelAliases (UInt64.ofNat k)).toNat) ∧
      cancelling_.key (twin cancelAliases (UInt64.ofNat k)).toNat = cancelling_.key k) := by sure
    have h := all i.toNat l
    rw [UInt64.ofNat_toNat] at h
    exact h
  checked s arr L := by
    have h : ∀ i : UInt64, i.toNat < 10 → Shows cancelling_ s (role s arr i) i.toNat := fun i l => L.shows i l
    exact ⟨cancellable_met h L.id (by rw [L.keeps.rest]; rfl) (by rw [L.keeps.rest]; rfl), returnable_met h⟩
  data := by sure
  derived := by sure

/-! ### Both instructions are accepted -/

/-- **The pool accepts this request**, without any assumption. -/
theorem request_accepted : ∃ t, entrypoint ACC_MEM_LO asking.state = .ok () t :=
  (request_goes_through small_asking asking_met (defaultCpiHandler_satisfies_cpiPolicyNested _)).imp fun _ h => h.1

/-- **And it accepts this cancellation**, without any assumption. -/
theorem cancellation_accepted : ∃ t, entrypoint ACC_MEM_LO cancelling_.state = .ok () t :=
  (cancel_goes_through small_cancelling cancelling_met fun _ _ _ _ _ => rfl).imp fun _ h => h.1

end PerpUpG0004.Loader.Wrapper.Example
