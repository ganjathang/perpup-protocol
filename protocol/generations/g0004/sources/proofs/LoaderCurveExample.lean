/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  The premises of the theorems that a sale and a reopening are accepted can all hold at once. For a bonding curve and for a fair launch
  one instruction with all its accounts is written out, and every premise is proved of it. The curve raises two units. In the sale the
  only buyer so far, who paid 0.2 units into the reserve, sells 10 of some 40 shares; the reopening is of a curve that one buyer filled.
  With the Token program of the runtime model nothing is left to assume: the program accepts these instructions.

  Where the records come from is shown at the end by evaluation, not by proof. The `#guard` lines evaluate the opening and both
  purchases and compare selected resulting accounts with the fixtures below. The offer and the curve, mint and escrow addresses follow
  from the opening terms and program id. The configuration address is derived separately. The other keys, the remaining account contents
  and the two stand-in responses in `serves` are supplied by the example.
-/
import PerpUpG0004.LoaderCurveSells
import PerpUpG0004.LoaderExample

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.Loader.Curve.Example

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Payment PerpUpG0004.Loader PerpUpG0004.Curve PerpUpG0004.Loader.Example
open PerpUpG0004.MarketUse (seeds)
open PerpUpG0004.LpSteps (tokenProgram)
open PerpUpG0004.CurveRecord PerpUpG0004.CurveGoes PerpUpG0004.CurveSellGoes PerpUpG0004.CurveSells PerpUpG0004.TokenTakes PerpUpG0004.CurveBurns

/-- A statement about numbers and bytes that are written out, for both kinds of curve. -/
local macro "sure" f:ident : tactic => `(tactic| (cases $f:ident <;> decide +kernel))

/-! ### The accounts: `fair` chooses the kind -/

def program : Pubkey := ⟨7, 7, 7, 7⟩
def seller : Pubkey := ⟨1, 1, 1, 1⟩
def sellerShares : Pubkey := ⟨3, 3, 3, 3⟩
def sellerQuote : Pubkey := ⟨6, 6, 6, 6⟩
def coinMint : Pubkey := ⟨9, 9, 9, 14⟩
def opener : Pubkey := ⟨10, 10, 10, 10⟩
def release : Pubkey := ⟨11, 11, 11, 11⟩
def priceAccount : Pubkey := ⟨12, 12, 12, 12⟩
/-- The digest of the terms in `opening`. -/
def offer (fair : Bool) : Pubkey :=
  if fair then ⟨10298292169578078921, 9669732161962805352, 9546544820367635616, 13016808625967136869⟩
  else ⟨6992941964724370107, 12887718812431478880, 13172017828089174944, 9711419926250506056⟩
/-- The address of the curve: that of its offer, of epoch 0 and of bump 255. -/
def place (fair : Bool) : Pubkey :=
  if fair then ⟨7025069790090332021, 16266101546509347528, 5047308179481721994, 13727954661972245287⟩
  else ⟨13379725791450799908, 11824373671487402240, 15540188650932976959, 6960470071154889326⟩
/-- The addresses that belong to the curve: its first share mint and its two escrows. -/
def shareMint (fair : Bool) : Pubkey :=
  if fair then ⟨15400478156617890609, 7570447940829379134, 4128176804691299735, 6622039911533138823⟩
  else ⟨18270089217879997425, 5136735979573770719, 83893156152908090, 1351453627627737564⟩
def escrow (fair : Bool) : Pubkey :=
  if fair then ⟨7732304745113950292, 6772044331753256880, 2298421713317376518, 3649390533599064165⟩
  else ⟨3389651751877080174, 8674211896777109341, 14586735307631594345, 15237230005249733847⟩
def feeEscrow (fair : Bool) : Pubkey :=
  if fair then ⟨18123132668137352497, 11128567432220017689, 5822130295571317641, 12961779452738145063⟩
  else ⟨2752436537793913548, 17682379693564580741, 4329117886184981576, 2582546790809948670⟩

/-- The shares for the first purchase of a curve, which puts `reserve` into it. -/
def sharesFor (fair : Bool) (reserve : UInt64) : UInt64 :=
  if fair then reserve * 200 else reserve * 4000000000 / (18000000 + reserve)
/-- The shares of the first example. -/
def issued (fair : Bool) : UInt64 := sharesFor fair 200000

/-- The record of a curve with a target of two units and a fee of 1%, after an opening and one purchase of `reserve`, or none. The
    buffer has 0.8% of the reserve, and of the rest of the fee a fifth is the protocol's. The others are for the pot, which a fair
    launch does not have: there they are the pool's. -/
def curveData (fair : Bool) (phase : UInt8) (frozenAt reserve : UInt64) : ByteArray :=
  let fee := reserve / 100
  let buffer := reserve * 80 / 10000
  let protocol := (fee - buffer) / 5
  let rest := fee - buffer - protocol
  let bought := reserve != 0
  record 688 [(0, u64ToLeBytes curveMagic), (8, [phase, 255]), (14, [if fair then kindFair else kindCurve]), (16, pubkeyToBytes coinMint),
    (48, pubkeyToBytes (shareMint fair)), (80, pubkeyToBytes (escrow fair)), (112, pubkeyToBytes (feeEscrow fair)), (144, pubkeyToBytes opener),
    (176, u64ToLeBytes 2000000), (184, u64ToLeBytes (18000000 + reserve)), (192, u64ToLeBytes (4000000000 - sharesFor fair reserve)),
    (200, u64ToLeBytes reserve), (208, u64ToLeBytes 100), (216, u64ToLeBytes 100), (224, u64ToLeBytes 1699990000), (232, u64ToLeBytes frozenAt),
    (248, u64ToLeBytes fee), (264, u64ToLeBytes buffer), (376, if bought then pubkeyToBytes release else []),
    (496, u64ToLeBytes (if bought then 6 else 0)), (576, pubkeyToBytes (offer fair)), (608, u64ToLeBytes (if fair then 0 else rest)),
    (616, u64ToLeBytes (if fair then rest else 0)), (624, u64ToLeBytes protocol), (648, u64ToLeBytes 3), (656, pubkeyToBytes priceAccount)]

/-- The mint of the shares, for which only the curve can sign. -/
def shareCoin (fair : Bool) (supply : UInt64) : ChainAcct :=
  ⟨shareMint fair, tokenProgram, 1461600, record 82 [(0, [1]), (4, pubkeyToBytes (place fair)), (36, u64ToLeBytes supply), (44, [6, 1])], false⟩

/-- **The sale**: 10 shares, for 0.04 units or more. -/
def sale (fair : Bool) : Instr where
  chain := chainOf [⟨seller, systemId, 1000000000, .empty, false⟩, ⟨place fair, program, 5679360, curveData fair phaseOpen 0 200000, false⟩,
    shareCoin fair (issued fair), tokens sellerShares (shareMint fair) seller (issued fair), coin quoteMint 1000000000,
    tokens (escrow fair) quoteMint (place fair) 200000, tokens sellerQuote quoteMint seller 0, tokens (feeEscrow fair) quoteMint (place fair) 2000,
    ⟨tokenProgram, systemId, 1, .empty, true⟩] 1000 1700000000
  metas := [⟨seller, true⟩, ⟨place fair, true⟩, ⟨shareMint fair, true⟩, ⟨sellerShares, true⟩, ⟨quoteMint, false⟩, ⟨escrow fair, true⟩, ⟨sellerQuote, true⟩,
    ⟨feeEscrow fair, true⟩, ⟨tokenProgram, false⟩]
  signers := [seller]
  data := record 18 [(0, [3]), (1, u64ToLeBytes 10000000), (9, u64ToLeBytes 40000)]
  program := program
  answers := defaultCpiHandler

/-- **The reopening**: a purchase filled the curve 600 seconds ago and froze it. -/
def reopening (fair : Bool) : Instr where
  chain := chainOf [⟨place fair, program, 5679360, curveData fair phaseFrozen 1700000000 2000000, false⟩] 1000 1700000600
  metas := [⟨place fair, true⟩]
  signers := []
  data := record 1 [(0, [5])]
  program := program
  answers := defaultCpiHandler

theorem token_answers : TokenAnswers defaultCpiHandler := fun _ _ _ _ _ => rfl
theorem burn_answers : BurnAnswers defaultCpiHandler := fun _ _ _ _ _ => rfl

/-! ### What both records have in common -/

variable {f : Bool} {s : SvmState} {a p : UInt64}

/-- The record lies at the address of its offer, and no key exists for that address. -/
theorem lies (fair : Bool) : pdaDerive (seeds curveTag (offer fair) [0, 0] ++ [255]) (pubkeyToBytes program) = pubkeyToBytes (place fair) :=
  lies_at (by sure fair)
theorem keyless (fair : Bool) : Ed25519.isOffCurveBytes (pubkeyToBytes (place fair)) = true := by sure fair

theorem small_sale (f : Bool) : (sale f).Small := ⟨by sure f, by sure f, by sure f⟩
theorem small_reopening (f : Bool) : (reopening f).Small := ⟨by sure f, by sure f, by sure f⟩

theorem is_curve {x : Instr} {i : Nat} (h : Shows x s a i) (own : readPubkey s p = program) (key : x.key i = place f)
    (owner : (x.account i).owner = program) (size : (x.account i).data.size = curveSize.toNat)
    (mark : 8 ≤ (x.account i).data.size ∧ byteArrayReadU64 (x.account i).data 0 = curveMagic)
    (name : Crv.offer.toNat + 32 ≤ (x.account i).data.size ∧ byteArrayReadPubkey (x.account i).data Crv.offer.toNat = offer f)
    (epoch : (Crv.epoch.toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data Crv.epoch.toNat = 0) ∧
      (Crv.epoch + 1).toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data (Crv.epoch + 1).toNat = 0)
    (bump : Crv.bump.toNat < (x.account i).data.size ∧ byteArrayRead (x.account i).data Crv.bump.toNat = 255) : IsCurve s a p where
  owner := (owner_is h owner).trans own.symm
  size := size_is h size
  mark := word_first h mark
  place := by
    unfold CurvePlace.offerAt
    rw [name_is h name, pair_is h epoch, byte_is h bump, own, key_is h key]
    exact lies f

/-! ### The reopening -/

theorem reopening_met (f : Bool) : Reopening (reopening f) where
  op := by sure f
  size := by sure f
  all := rfl
  checked s arr L := by
    have h : Shows (reopening f) s (s.readU64 (arr + 8 * 0)) 0 := L.shows 0 (by sure f)
    have now : s.unixTimestamp = 1700000600 := by rw [L.keeps.rest]; rfl
    refine ⟨is_curve (f := f) h L.id (by sure f) (by sure f) (by sure f) (by sure f) (by sure f) (by sure f) (by sure f),
      h.writable.mpr (by sure f), byte_is h (by sure f), ?_, by rw [now]; decide⟩
    rw [quad_is h (o := Crv.frozenAt) (v := 1700000000) (by sure f), now]
    decide

/-! ### The sale -/

section
variable {P : UInt64 → UInt64}

/-- Every account of the sale, as the loader lays it out. -/
def Out (f : Bool) (s : SvmState) (P : UInt64 → UInt64) : Prop := ∀ i : UInt64, i.toNat < 9 → Shows (sale f) s (P i) i.toNat

theorem checked_met (h : Out f s P) (own : readPubkey s p = program) : Checked s P p seller := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  refine {
    signed := h0.signer.mpr (by sure f)
    writes := fun i m => ?_
    quote := key_is h4 (by sure f)
    curve := is_curve (f := f) h1 own (by sure f) (by sure f) (by sure f) (by sure f) (by sure f) (by sure f) (by sure f)
    opened := byte_is h1 (by sure f)
    shares := (key_is h2 (v := shareMint f) (by sure f)).trans (name_is h1 (by sure f)).symm
    escrow := (key_is h5 (v := escrow f) (by sure f)).trans (name_is h1 (by sure f)).symm
    fees := (key_is h7 (v := feeEscrow f) (by sure f)).trans (name_is h1 (by sure f)).symm
    seller := by rw [key_is h0 (v := seller) (by sure f)]; decide
    paid := ?_ }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.writable.mpr (by sure f)
    · exact h2.writable.mpr (by sure f)
    · exact (h 3 (by decide)).writable.mpr (by sure f)
    · exact h5.writable.mpr (by sure f)
    · exact h6.writable.mpr (by sure f)
    · exact h7.writable.mpr (by sure f)
  · refine ⟨⟨owner_is h6 (by sure f), size_is h6 (by sure f), (name_first h6 (v := quoteMint) (by sure f)).trans (key_is h4 (by sure f)).symm,
      name_is h6 (by sure f), byte_is h6 (by sure f)⟩, half_is h6 (by sure f), half_is h6 (by sure f), ?_, ?_, by decide, by decide, ?_⟩
    · rw [key_is h1 (v := place f) (by sure f)]; sure f
    · rw [own]; decide
    · rw [key_is h6 (v := sellerQuote) (by sure f)]; decide

theorem tokens_met (h : Out f s P) : Tokens P s := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have k0 := key_is h0 (v := seller) (by sure f)
  have k1 := key_is h1 (v := place f) (by sure f)
  have k2 := key_is h2 (v := shareMint f) (by sure f)
  have k4 := key_is h4 (v := quoteMint) (by sure f)
  refine {
    token := key_is (h 8 (by decide)) (by sure f)
    quote := ⟨owner_is h4 (by sure f), size_is h4 (by sure f), byte_is h4 (by sure f), byte_is h4 (by sure f)⟩
    mint := ⟨owner_is h2 (by sure f), size_is h2 (by sure f), byte_is h2 (by sure f), byte_is h2 (by sure f)⟩
    shares := ?_
    plain3 := half_is h3 (by sure f)
    free3 := fun e => absurd ((half_is h3 (v := 0) (by sure f)).symm.trans e.1) (by decide)
    escrow := ?_
    plain5 := half_is h5 (by sure f)
    free5 := half_is h5 (by sure f)
    dest := ⟨seller, ?_⟩
    plain6 := half_is h6 (by sure f)
    fees := ?_
    plain7 := half_is h7 (by sure f)
    free7 := half_is h7 (by sure f)
    small0 := by rw [size_is h0 (v := 0) (by sure f)]; decide }
  · rw [k2, k0]; exact ⟨owner_is h3 (by sure f), size_is h3 (by sure f), name_first h3 (by sure f), name_is h3 (by sure f), byte_is h3 (by sure f)⟩
  · rw [k4, k1]; exact ⟨owner_is h5 (by sure f), size_is h5 (by sure f), name_first h5 (by sure f), name_is h5 (by sure f), byte_is h5 (by sure f)⟩
  · rw [k4]; exact ⟨owner_is h6 (by sure f), size_is h6 (by sure f), name_first h6 (by sure f), name_is h6 (by sure f), byte_is h6 (by sure f)⟩
  · rw [k4, k1]; exact ⟨owner_is h7 (by sure f), size_is h7 (by sure f), name_first h7 (by sure f), name_is h7 (by sure f), byte_is h7 (by sure f)⟩

theorem numbers_met (h : Out f s P) : Numbers s P 10000000 40000 0 := by
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  have supply : s.readU64 (P 2 + 88 + 36) = issued f := quad_is h2 (by sure f)
  have b3 : held s (P 3) = (issued f).toNat := congrArg UInt64.toNat (quad_is h3 (o := 64) (by sure f))
  have b5 : held s (P 5) = 200000 := congrArg UInt64.toNat (quad_is h5 (o := 64) (v := 200000) (by sure f))
  have b6 : held s (P 6) = 0 := congrArg UInt64.toNat (quad_is h6 (o := 64) (v := 0) (by sure f))
  have b7 : held s (P 7) = 2000 := congrArg UInt64.toNat (quad_is h7 (o := 64) (v := 2000) (by sure f))
  have target : s.readU64 (P 1 + 88 + Crv.target) = 2000000 := quad_is h1 (by sure f)
  have quote : s.readU64 (P 1 + 88 + Crv.virtualQuote) = 18200000 := quad_is h1 (by sure f)
  have shares : s.readU64 (P 1 + 88 + Crv.virtualShares) = 4000000000 - issued f := quad_is h1 (by sure f)
  have reserve : s.readU64 (P 1 + 88 + Crv.reserve) = 200000 := quad_is h1 (by sure f)
  have rate : s.readU64 (P 1 + 88 + Crv.feeBps) = 100 := quad_is h1 (by sure f)
  have buffer : s.readU64 (P 1 + 88 + Crv.buffer) = 1600 := quad_is h1 (by sure f)
  have held_ : s.readU64 (P 1 + 88 + Crv.ownerlessHeld) = 0 := quad_is h1 (by sure f)
  have pot : s.readU64 (P 1 + 88 + Crv.pot) = (if f then 0 else 320) := quad_is h1 (by sure f)
  have part_ : s.readU64 (P 1 + 88 + Crv.poolPart) = (if f then 320 else 0) := quad_is h1 (by sure f)
  have protocol : s.readU64 (P 1 + 88 + Crv.protocol) = 80 := quad_is h1 (by sure f)
  have carry : s.readU64 (P 1 + 88 + Crv.carry) = 0 := quad_is h1 (by sure f)
  have kind : s.readU8 (P 1 + 88 + Crv.kind) = if f then kindFair else kindCurve := byte_is h1 (by sure f)
  have out : outOf s P 10000000 = if f then 50000 else 45889 := by
    unfold outOf; rw [kind, supply, reserve, quote, shares]; sure f
  have issued_ : issuedOf s (P 1) = issued f := by unfold issuedOf; rw [target, shares]; sure f
  have fee : feeOf s P 10000000 = if f then 500 else 459 := by unfold feeOf; rw [out, rate]; sure f
  have mine : partOf s P 10000000 = if f then 0 else 156 := by
    unfold partOf potAfter; simp only [Fair, kind, pot, carry, fee, supply, issued_]; sure f
  exact {
    some := by decide
    supplied := by rw [supply]; sure f
    holds := by rw [b3]; sure f
    issued := by rw [issued_]; sure f
    room := by rw [shares]; sure f
    rate := by rw [rate]; decide
    within := by rw [out, reserve]; sure f
    escrow := by rw [reserve, b5]; decide
    fees := by unfold owed kept at_; rw [buffer, pot, part_, protocol, held_, b7]; sure f
    carry := by unfold Remainder at_; rw [carry]; decide
    bounded := by rw [b5, b6, b7]; decide
    least_ := by rw [out, fee, mine]; sure f
    zero := by rw [out, fee, mine]; sure f }
end

/-- **All premises of `sell_goes_through` hold of the sale above**, for both kinds. -/
theorem selling_met (f : Bool) : Selling (sale f) where
  op := by sure f
  size := by sure f
  all := rfl
  different := show ∀ i < 9, ∀ j < i, (sale f).key j ≠ (sale f).key i by sure f
  flag := by sure f
  checked s arr L := by
    have h : Out f s (fun i => s.readU64 (arr + 8 * i)) := fun i l => L.shows i l
    have e : byteArrayReadU64 (sale f).data 1 = 10000000 ∧ byteArrayReadU64 (sale f).data 9 = 40000 ∧ byteArrayRead (sale f).data 17 = 0 := by sure f
    rw [e.1, e.2.1, e.2.2]
    exact ⟨⟨seller, checked_met h L.id⟩, tokens_met h, numbers_met h⟩
  data := by sure f
  derived := by rw [show (sale f).key 1 = place f by sure f]; exact keyless f

/-! ### Both instructions are accepted -/

/-- **A bonding curve and a fair launch accept this sale**, without any assumption. -/
theorem sale_accepted (f : Bool) : ∃ t, entrypoint ACC_MEM_LO (sale f).state = .ok () t :=
  sell_goes_through (small_sale f) (selling_met f) token_answers burn_answers

/-- **And both open again**, without any assumption. -/
theorem reopening_accepted (f : Bool) : ∃ t, entrypoint ACC_MEM_LO (reopening f).state = .ok () t ∧
    t.readU8 ((reopening f).slot 0 + 88 + Crv.phase) = phaseOpen :=
  reopen_goes_through (small_reopening f) (reopening_met f)

/-! ### Where the records come from

Tests by evaluation. The opener opens the curve, the holder of the examples makes its first purchase, and what the Curve leaves is
compared with the accounts that the next instruction starts from. -/

def register : Pubkey := ⟨REGISTER_PROGRAM_0, REGISTER_PROGRAM_1, REGISTER_PROGRAM_2, REGISTER_PROGRAM_3⟩
def config : Pubkey := createProgramAddress (u32ToLeBytes configTag ++ [255]) register
def mintSlot : Pubkey := ⟨13, 13, 13, 13⟩

/-- What an opening reads of a record of the price program. -/
def priceData : ByteArray :=
  record 304 [(0, u64ToLeBytes 0xcdf47e9d6323f122), (40, [1]), (41, pubkeyToBytes coinMint), (89, u32ToLeBytes 0xfffffffa),
    (109, u64ToLeBytes Policy.PRICE_TIMING), (117, u64ToLeBytes Policy.PRICE_COUNTS), (288, [3])]

/-- The programs that an opening calls. The runtime model does not know two of its calls, and a stand-in answers them: the Token
    program's InitializeMint2 writes authority, decimals and the mark of an initialised mint, and the Register accepts every
    reservation and writes nothing. -/
def serves : VerifyCpiHandler := fun m call =>
  let called := readPubkey { mem := m } call.progKeyPtr
  if called = register then (0, m)
  else if called = tokenProgram ∧ m call.dataPtr = 20 then
    let mint := memReadU64 m call.metasPtr + 80
    (0, memWriteU8 (memWriteU8 (memCopyBytes (memWriteU32 m mint 1) (mint + 4) (call.dataPtr + 2) 32) (mint + 44) (m (call.dataPtr + 1)))
      (mint + 45) 1)
  else defaultCpiHandler m call

/-- The opening, with rent at 6,960 lamports a byte and 128 bytes more for each account. -/
def opening (fair : Bool) : Instr where
  chain := chainOf [⟨opener, systemId, 1000000000, .empty, false⟩, coin quoteMint 1000000000, ⟨tokenProgram, systemId, 1, .empty, true⟩,
    ⟨systemId, systemId, 1, .empty, true⟩, ⟨register, systemId, 1, .empty, true⟩, coin coinMint 1000000000,
    ⟨priceAccount, ⟨SOURCE_PROGRAM_0, SOURCE_PROGRAM_1, SOURCE_PROGRAM_2, SOURCE_PROGRAM_3⟩, 3006720, priceData, false⟩] 800 1699990000
  metas := [⟨opener, true⟩, ⟨place fair, true⟩, ⟨shareMint fair, true⟩, ⟨escrow fair, true⟩, ⟨feeEscrow fair, true⟩, ⟨quoteMint, false⟩,
    ⟨tokenProgram, false⟩, ⟨systemId, false⟩, ⟨config, false⟩, ⟨mintSlot, true⟩, ⟨register, false⟩, ⟨coinMint, false⟩, ⟨systemId, false⟩,
    ⟨priceAccount, false⟩]
  signers := [opener]
  data := record 105 [(1, pubkeyToBytes coinMint), (35, u64ToLeBytes 890880), (43, u64ToLeBytes 6960), (59, u64ToLeBytes 2000000),
    (67, [100, 0]), (69, [100, 0]), (71, [3]), (72, pubkeyToBytes priceAccount), (104, [if fair then kindFair else kindCurve])]
  program := program
  answers := serves

/-- The first purchase, which pays `net` into the reserve of a curve that was just opened. -/
def purchase (fair : Bool) (net : UInt64) : Instr where
  chain := chainOf [⟨seller, systemId, 1000000000, .empty, false⟩, ⟨place fair, program, 5679360, curveData fair phaseOpen 0 0, false⟩,
    shareCoin fair 0, tokens sellerShares (shareMint fair) seller 0, coin quoteMint 1000000000, tokens (escrow fair) quoteMint (place fair) 0,
    tokens sellerQuote quoteMint seller 2020000, tokens (feeEscrow fair) quoteMint (place fair) 0, ⟨tokenProgram, systemId, 1, .empty, true⟩,
    ⟨config, register, 2672640, record 256 [(0, u64ToLeBytes configMagic), (8, [255]), (88, pubkeyToBytes release), (120, u64ToLeBytes 6)], false⟩]
    900 1700000000
  metas := [⟨seller, true⟩, ⟨place fair, true⟩, ⟨shareMint fair, true⟩, ⟨sellerShares, true⟩, ⟨quoteMint, false⟩, ⟨escrow fair, true⟩, ⟨sellerQuote, true⟩,
    ⟨feeEscrow fair, true⟩, ⟨tokenProgram, false⟩, ⟨config, false⟩]
  signers := [seller]
  data := record 35 [(0, [2]), (1, u64ToLeBytes net), (9, u64ToLeBytes 2020000), (17, u64ToLeBytes 1), (27, u64ToLeBytes 6)]
  program := program
  answers := defaultCpiHandler

/-- The instruction is accepted, and afterwards these positions hold these accounts: owner, lamports and every byte. -/
def leaves (x : Instr) (left : List (Nat × ChainAcct)) : Bool :=
  match entrypoint ACC_MEM_LO x.state with
  | .err _ _ => false
  | .ok _ t => left.all fun (i, a) =>
    let p := x.slot i
    decide (readPubkey t (p + 8) = a.key) && decide (readPubkey t (p + 40) = a.owner) && t.readU64 (p + 72) == a.lamports &&
      t.readU64 (p + 80) == UInt64.ofNat a.data.size && (List.range a.data.size).all fun k => t.mem (p + 88 + UInt64.ofNat k) == a.data.get! k

/-- The opening leaves the curve, the share mint and the two escrows with which the purchase starts. -/
def openingLeaves (fair : Bool) : Bool :=
  let x := purchase fair 200000
  leaves (opening fair) [(1, x.account 1), (2, x.account 2), (3, x.account 5), (4, x.account 7)]
#guard openingLeaves false
#guard openingLeaves true

/-- The purchase before the sale leaves the curve, the supply, the buyer's shares and the two escrows with which the sale starts. -/
def purchaseLeaves (fair : Bool) : Bool := leaves (purchase fair 200000) ([1, 2, 3, 5, 7].map fun i => (i, (sale fair).account i))
#guard purchaseLeaves false
#guard purchaseLeaves true

/-- The purchase of the whole target leaves the frozen curve that the reopening starts from, and all that belongs to it. -/
def fillingLeaves (fair : Bool) : Bool :=
  let shares := sharesFor fair 2000000
  leaves (purchase fair 2000000) [(1, (reopening fair).account 0), (2, shareCoin fair shares), (3, tokens sellerShares (shareMint fair) seller shares),
    (5, tokens (escrow fair) quoteMint (place fair) 2000000), (7, tokens (feeEscrow fair) quoteMint (place fair) 20000)]
#guard fillingLeaves false
#guard fillingLeaves true

end PerpUpG0004.Loader.Curve.Example
