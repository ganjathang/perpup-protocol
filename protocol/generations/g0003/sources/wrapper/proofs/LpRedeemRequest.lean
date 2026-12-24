/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  A redemption request without a lot (flag `NoLock`): the checks of `requestRedeem`, the move of the shares into the
  share escrow, the counter and the record.
-/
import PerpUpG0003.LpRequests

namespace PerpUpG0003.LpRequests

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0003.Steps PerpUpG0003.Orders PerpUpG0003.Payment PerpUpG0003.LpHandlers
  PerpUpG0003.LpExits PerpUpG0003.LpCreate PerpUpG0003.Wrapper
open PerpUpG0003.LpReturn (raise_ok)

/-- The word to be stored lies apart from the words that the block holds. -/
local macro "disjoint" : tactic => `(tactic| simp [Ask.user, Ask.pool, Ask.request, Ask.program, Ask.amount, Ask.minOut, Ask.quoteAcc,
  Ask.shareAcc, Ask.system, Ask.nonce, Ask.kind, Ask.flags, Ask.lot, Ask.maxForfeit, Ask.fund, Ask.bump])

/-- One of the words that the block holds. -/
local macro "member" : tactic => `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ### The checks of a redemption request -/

/-- What the source checks before it takes a redemption request, all of it read in the state before the instruction. -/
structure RedeemChecks (s : SvmState) (program data : UInt64) (a : UInt64 → UInt64) : Prop where
  signed : s.readU8 (a 0 + 1) ≠ 0
  isPool : IsPool s (a 1) program
  market : readPubkey s (a 2 + 8) = readPubkey s (a 1 + 88 + Pool.market)
  escrow : readPubkey s (a 3 + 8) = readPubkey s (a 1 + 88 + Pool.shareEscrow)
  shareMint : readPubkey s (a 7 + 8) = readPubkey s (a 1 + 88 + Pool.shareMint)
  token : readPubkey s (a 8 + 8) = tokenProgram
  system : readPubkey s (a 9 + 8) = ⟨0, 0, 0, 0⟩
  shares : s.readU64 (data + 1) ≠ 0
  active : readPubkey s (a 2 + 40) = coreProgram ∧ s.readU8 (a 2 + 88 + Mkt.status) = 0
  /-- The share account is a token account of the share mint that the signer owns, undelegated, with no close authority. -/
  shareAcc : readPubkey s (a 5 + 40) = tokenProgram ∧ readPubkey s (a 5 + 88) = readPubkey s (a 7 + 8) ∧
    readPubkey s (a 5 + 88 + Tok.owner) = readPubkey s (a 0 + 8)
  undelegated : s.readU32 (a 5 + 88 + Tok.delegate) = 0 ∧ s.readU32 (a 5 + 88 + Tok.closeAuthority) = 0
  quoteAcc : readPubkey s (a 6 + 40) = tokenProgram ∧ readPubkey s (a 6 + 88) = quoteMint ∧
    readPubkey s (a 6 + 88 + Tok.owner) = readPubkey s (a 0 + 8)

instance (a d p : UInt64) : Silent (checkRedeem a d p) := by silent [checkRedeem, keyAt]

theorem checkRedeem_ok {arr data p : UInt64} {u : Unit} {s t : SvmState} (h : checkRedeem arr data p s = .ok u t) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    t = s ∧ readPubkey s (a 2 + 8) = readPubkey s (p + Pool.market) ∧ readPubkey s (a 3 + 8) = readPubkey s (p + Pool.shareEscrow) ∧
      readPubkey s (a 7 + 8) = readPubkey s (p + Pool.shareMint) ∧
      readPubkey s (a 8 + 8) = tokenProgram ∧ readPubkey s (a 9 + 8) = ⟨0, 0, 0, 0⟩ ∧ s.readU64 (data + 1) ≠ 0 ∧
      (readPubkey s (a 2 + 40) = coreProgram ∧ s.readU8 (a 2 + 88 + Mkt.status) = 0) ∧
      (readPubkey s (a 5 + 40) = tokenProgram ∧ readPubkey s (a 5 + 88) = readPubkey s (a 7 + 8) ∧
        readPubkey s (a 5 + 88 + Tok.owner) = readPubkey s (a 0 + 8)) ∧
      (s.readU32 (a 5 + 88 + Tok.delegate) = 0 ∧ s.readU32 (a 5 + 88 + Tok.closeAuthority) = 0) ∧
      (readPubkey s (a 6 + 40) = tokenProgram ∧ readPubkey s (a 6 + 88) = quoteMint ∧
        readPubkey s (a 6 + 88 + Tok.owner) = readPubkey s (a 0 + 8)) := by
  intro a
  unfold checkRedeem keyAt at h
  obtain ⟨_, u1, h1, g1⟩ := bind_ok.mp h
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨user, u1, h1, g2⟩ := bind_ok.mp g1
  obtain ⟨_, u2, h2, h1⟩ := bind_ok.mp h1
  obtain ⟨rfl, k⟩ := acc_ok.mp h2
  subst u2
  obtain ⟨rfl, k⟩ := pure_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g3⟩ := bind_ok.mp g2
  obtain ⟨market, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g4⟩ := bind_ok.mp g3
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g5⟩ := bind_ok.mp g4
  obtain ⟨escrow, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g6⟩ := bind_ok.mp g5
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g7⟩ := bind_ok.mp g6
  obtain ⟨mint, k⟩ := key_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g8⟩ := bind_ok.mp g7
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g9⟩ := bind_ok.mp g8
  obtain ⟨token, k⟩ := token_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g10⟩ := bind_ok.mp g9
  obtain ⟨rfl, k⟩ := acc_ok.mp h1
  subst u1
  obtain ⟨_, u1, h1, g13⟩ := bind_ok.mp g10
  have : ∀ x, Reads (requireSystem x) := fun x => by only_reads [requireSystem, systemKey, keyIs]
  have system : readPubkey s (s.readU64 (arr + 8 * 9) + 8) = ⟨0, 0, 0, 0⟩ := by
    have e := h1
    simp only [requireSystem, systemKey, bind_ok, is_ok, require_ok] at e
    obtain ⟨_, _, ⟨rfl, -⟩, z, -⟩ := e
    exact of_decide_eq_true z
  obtain rfl := reads h1
  obtain ⟨am, u2, h2, g14⟩ := bind_ok.mp g13
  obtain ⟨rfl, k⟩ := load64_ok.mp h2
  subst u2
  obtain ⟨_, u2, h2, g15⟩ := bind_ok.mp g14
  obtain ⟨shares, k⟩ := require_ok.mp h2
  subst u2
  obtain ⟨st, u2, h2, g16⟩ := bind_ok.mp g15
  obtain rfl := reads h2
  obtain ⟨_, u3, h3, g17⟩ := bind_ok.mp g16
  obtain ⟨status, k⟩ := require_ok.mp h3
  subst u3
  have z : st = 0 := eq_of_beq status
  rw [z] at h2
  have active := active_ok h2
  obtain ⟨_, u3, h3, g18⟩ := bind_ok.mp g17
  obtain ⟨rfl, k⟩ := acc_ok.mp h3
  subst u3
  obtain ⟨_, u3, h3, g19⟩ := bind_ok.mp g18
  obtain ⟨rfl, k⟩ := acc_ok.mp h3
  subst u3
  obtain ⟨b, u3, h3, g20⟩ := bind_ok.mp g19
  obtain ⟨rfl, q1⟩ := tokens_ok h3
  obtain ⟨_, u4, h4, g21⟩ := bind_ok.mp g20
  obtain ⟨b1, k⟩ := require_ok.mp h4
  subst u4
  obtain ⟨_, u4, h4, g22⟩ := bind_ok.mp g21
  obtain ⟨rfl, k⟩ := acc_ok.mp h4
  subst u4
  obtain ⟨d, u5, h5, g27⟩ := bind_ok.mp g22
  have : ∀ x, Reads (undelegated x) := fun x => by only_reads [undelegated]
  obtain rfl := reads h5
  obtain ⟨_, u6, h6, g28⟩ := bind_ok.mp g27
  obtain ⟨b3, k⟩ := require_ok.mp h6
  subst u6
  have d' : d = true := b3
  rw [d'] at h5
  have un := (undelegated_ok h5).2
  obtain ⟨_, u7, h7, g29⟩ := bind_ok.mp g28
  obtain ⟨rfl, k⟩ := acc_ok.mp h7
  subst u7
  obtain ⟨c, u8, h8, g30⟩ := bind_ok.mp g29
  have : ∀ x y, Reads (quoteAccountOf x y) := fun x y => by
    only_reads [quoteAccountOf]
  obtain rfl := reads h8
  obtain ⟨b4, k⟩ := require_ok.mp g30
  have c' : c = true := b4
  rw [c'] at h8
  have quote := (quoteAccount_ok h8).2
  obtain ⟨o1, -, m1, w1⟩ := q1 b1
  exact ⟨k, market, escrow, mint, token, system, by simpa using shares, active, ⟨o1, m1, w1⟩, un,
    ⟨quote.1, quote.2.2.1, quote.2.2.2⟩⟩

/-- The funding target that a redemption request names for its account: `rentBase + rentPerByte * 208`. -/
def redeemTarget (s : SvmState) (data : UInt64) : UInt64 := s.readU64 (data + 34) + s.readU64 (data + 42) * requestSize

instance (d : UInt64) : Silent (redeemFund d) := by silent [redeemFund, fundTarget]

theorem fund_ok {data v : UInt64} {s t : SvmState} (h : redeemFund data s = .ok v t) :
    v = s.readU64 (data + 34) + s.readU64 (data + 42) * requestSize ∧ t = s := by
  steps [redeemFund, fundTarget] at h
  obtain ⟨_, _, h⟩ := h
  exact h

/-- What holds when a redemption request without a lot has been taken. `flags` is byte 17 of the instruction data. -/
def Requested (s t : SvmState) (program data : UInt64) (a : UInt64 → UInt64) (flags : UInt8) : Prop :=
  RedeemChecks s program data a ∧ (s.readU64 (a 4 + 80) = 0 ∧ readPubkey s (a 4 + 40) = ⟨0, 0, 0, 0⟩) ∧
    (t.readU64 (a 1 + 88 + Pool.pendingRedeemShares)).toNat =
      (s.readU64 (a 1 + 88 + Pool.pendingRedeemShares)).toNat + (s.readU64 (data + 1)).toNat ∧
    ∃ bump, Written t (a 4 + 88) bump 1 flags (s.readU32 (data + 22)) (s.readU32 (data + 18)) (readPubkey s (a 1 + 8))
      (readPubkey s (a 0 + 8)) (readPubkey s (a 6 + 8)) (readPubkey s (a 5 + 8)) (s.readU64 (data + 1)) (s.readU64 (data + 9))
      (s.readU64 (data + 26))

/-- The second half of RequestRedeem without a lot: the counter, the two orders and the record. -/
theorem redeem_rest {arr data program ask b fl : UInt64} {s t20 : SvmState} (i : Input s arr 10) (room : 4096 ≤ s.stackSp.toNat)
    (nd : Near s data) (dd : DataKept s data arr 10) (dp : DataKept s (program - 1) arr 10)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 0) ∨ x = s.readU64 (arr + 8 * 1) ∨ x = s.readU64 (arr + 8 * 5) ∨
      x = s.readU64 (arr + 8 * 6) ∨ x = s.readU64 (arr + 8 * 8) ∨ x = s.readU64 (arr + 8 * 9)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩)
    (checks : RedeemChecks s program data (fun i => s.readU64 (arr + 8 * i)))
    (len4 : s.readU64 (s.readU64 (arr + 8 * 4) + 80) = 0) (key4 : readPubkey s (s.readU64 (arr + 8 * 4) + 40) = ⟨0, 0, 0, 0⟩)
    (u20 : Uses 600 s t20) (sp20 : t20.stackSp.toNat ≤ ask.toNat) (above : ask.toNat + 144 ≤ s.stackSp.toNat)
    (low : s.stackSp.toNat ≤ ask.toNat + 328) (hd20 : t20.cpiHandler = s.cpiHandler)
    (h20 : Has t20 ask [(Ask.bump, b), (Ask.maxForfeit, s.readU64 (data + 26)), (Ask.lot, (s.readU32 (data + 18)).toUInt64), (Ask.flags, fl), (Ask.kind, kindRedemption), (Ask.nonce, (s.readU32 (data + 22)).toUInt64), (Ask.system, s.readU64 (arr + 8 * 9)), (Ask.shareAcc, s.readU64 (arr + 8 * 5)), (Ask.quoteAcc, s.readU64 (arr + 8 * 6)), (Ask.minOut, s.readU64 (data + 9)), (Ask.amount, s.readU64 (data + 1)), (Ask.program, program), (Ask.request, s.readU64 (arr + 8 * 4)), (Ask.pool, s.readU64 (arr + 8 * 1)), (Ask.user, s.readU64 (arr + 8 * 0))]) :
    Runs (creation (s.readU64 (arr + 8 * 9)) (s.readU64 (arr + 8 * 0)) (s.readU64 (arr + 8 * 4)) (s.readU64 (s.readU64 (arr + 8 * 4) + 72))
        (redeemTarget s data) requestSize (readPubkey s program) ++
      [Asks ⟨s.readU64 (arr + 8 * 8), s.readU64 (arr + 8 * 5), s.readU64 (arr + 8 * 7), s.readU64 (arr + 8 * 3), s.readU64 (arr + 8 * 0),
        s.readU64 (data + 1)⟩])
      (fun t => Requested s t program data (fun i => s.readU64 (arr + 8 * i)) fl.toUInt8)
      (do
        openWithoutLot ask (s.readU64 (arr + 8 * 1) + 88) data
        let shares ← loadU64 data 1
        tokenTransferChecked (← acc arr 8) (← acc arr 5) (← acc arr 7) (← acc arr 3) (← acc arr 0) shares 6
        writeRequest ask) t20 := by
  let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
  let amount := s.readU64 (data + 1)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 10) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  have isPool : IsPool s (a 1) program := checks.isPool
  have csys : readPubkey s (a 9 + 8) = ⟨0, 0, 0, 0⟩ := checks.system
  have big (k : UInt64) (h : k.toNat < 10) : ACC_MEM_LO.toNat ≤ (a k).toNat ∧ (a k).toNat < 2 ^ 62 := in' k h
  have p88 : (a 1 + 88).toNat = (a 1).toNat + 88 := by
    have := big 1 (by decide)
    exact plus (by simp; omega)
  have a1big := big 1 (by decide)
  have a4big := big 4 (by decide)
  have w152 : ask.toNat + 152 < ACC_MEM_LO.toNat := by omega
  have w : ask.toNat + 152 < 2 ^ 64 := by omega
  have e78 : program - 1 - 7 = program - 8 := by
    apply UInt64.toNat_inj.mp
    have := program.toNat_lt
    simp [UInt64.toNat_sub]
    omega
  unfold openWithoutLot
  simp only [bind_next]
  refine .next fun am t21 k21 => ?_
  obtain ⟨e21, rfl⟩ := load64_ok.mp k21
  have d21 : am = amount := by
    rw [e21]; exact h20.get (off := Ask.amount) (v := amount) (by member)
  rw [d21]
  refine .next fun _ T k22 => ?_
  have pending : (a 1 + 88 + Pool.pendingRedeemShares).toNat = (a 1).toNat + 656 := by
    have z : (a 1 + 88 + Pool.pendingRedeemShares).toNat = (a 1 + 88).toNat + 568 := plus (by rw [p88]; have := a1big.2; change _ + 568 < _; omega)
    omega
  have before : t21.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = s.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
    u20.r64 (by omega) (by omega)
  obtain ⟨fits, eT⟩ := raise_fits k22
  rw [before] at fits eT
  have xT := wrote64 t21 (p := a 1 + 88 + Pool.pendingRedeemShares)
    (v := s.readU64 (a 1 + 88 + Pool.pendingRedeemShares) + amount) (by omega)
  rw [← eT] at xT
  have rT : Ran 600 s T := u20.ran.wrote xT (by omega)
  have hdT : T.cpiHandler = s.cpiHandler := (handler_ok k22).trans hd20
  have spT : T.stackSp.toNat ≤ ask.toNat := by rw [xT.sp]; exact sp20
  have stack (off : UInt64) (l : off.toNat ≤ 144) : T.readU64 (ask + off) = t21.readU64 (ask + off) := by
    have e : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    exact xT.r64 (by omega) (by omega)
  have dr := dd.region.1
  have d8 : ACC_MEM_LO.toNat ≤ (data - 7).toNat ∧ (data - 7).toNat < 2 ^ 62 := dd.region
  have dn : data.toNat = (data - 7).toNat + 7 := by
    have h : (data - 7 + 7).toNat = (data - 7).toNat + 7 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have dataT (o : UInt64) (l : o.toNat ≤ 42) : T.readU64 (data + o) = s.readU64 (data + o) := by
    have e : (data + o).toNat = data.toNat + o.toNat := plus (by omega)
    have far : (data + o).toNat + 8 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (data + o).toNat := by
      have : extent = 10328 := rfl
      rw [e, pending]
      have y : (data - 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (data - 7).toNat := dd.apart 1 (by decide)
      generalize (data - 7).toNat = d7 at dn d8 y
      omega
    exact (xT.r64 (by omega) (by omega)).trans (u20.word nd (by omega))
  refine .next fun fd t23 k23 => ?_
  obtain ⟨e23, z23⟩ := fund_ok k23
  rw [z23]
  have d23 : fd = redeemTarget s data := by
    rw [e23]; unfold redeemTarget; rw [dataT 34 (by decide), dataT 42 (by decide)]
  refine .next fun rq t24 k24 => ?_
  obtain ⟨e24, z24⟩ := load64_ok.mp k24
  rw [z24]
  have d24 : rq = a 4 := e24.trans ((stack Ask.request (by decide)).trans (h20.get (by member)))
  rw [d24]
  refine .next fun _ t25 k25 => ?_
  have : Reads (requireFunded (a 4) fd) := by only_reads [requireFunded, AccountView.lamports]
  have z25 := reads k25
  rw [z25]
  refine .next fun _ F k26 => ?_
  have hdF : F.cpiHandler = s.cpiHandler := (handler_ok k26).trans hdT
  obtain rfl := store64_ok.mp k26
  have e112 : (ask + Ask.fund).toNat = ask.toNat + 112 := plus (n := 112) (by simp; omega)
  have xF := wrote64 T (p := ask + Ask.fund) (v := fd) (by omega)
  have hasT : Has T ask _ := h20.keep w fun x lx hx => xT.mem x (by omega)
  have hasF := Has.put (off := Ask.fund) (v := fd) hasT w (by decide) (by disjoint)
  generalize hF : T.writeU64 (ask + Ask.fund) fd = F at hdF xF hasF ⊢
  have rF : Ran 600 s F := ⟨fun x hx hl => (xF.mem x (Or.inr (by omega))).trans (rT.mem x hx hl), by rw [xF.sp]; exact rT.low,
    by rw [xF.sp]; exact rT.room⟩
  have spF : F.stackSp.toNat ≤ ask.toNat := by rw [xF.sp]; exact spT
  have keepF (p : UInt64) (h : p.toNat + 8 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ p.toNat) (k : p.toNat + 8 ≤ 2 ^ 64) :
      F.readU64 p = T.readU64 p := xF.r64 (by omega) k
  have keyF (p : UInt64) (h : p.toNat + 32 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ p.toNat) (k : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey F p = readPubkey T p := key_same k fun x l r => xF.mem x (by omega)
  have pn : program.toNat = (program - 8).toNat + 8 := by
    have r : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := by
      have := dp.region
      rwa [e78] at this
    have h : (program - 8 + 8).toNat = (program - 8).toNat + 8 := plus (by simp; omega)
    rwa [UInt64.sub_add_cancel] at h
  have preg : ACC_MEM_LO.toNat ≤ (program - 8).toNat ∧ (program - 8).toNat < 2 ^ 62 := e78 ▸ dp.region
  have papart : (program - 8).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (program - 8).toNat := e78 ▸ dp.apart 1 (by decide)
  have progT : readPubkey T program = readPubkey s program := by
    have far : program.toNat + 32 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ program.toNat := by
      have : extent = 10328 := rfl
      omega
    refine (key_same (by omega) fun x lx hx => xT.mem x (by omega)).trans (u20.key (by omega) (by omega))
  have ne41 : a 4 ≠ a 1 := by
    intro h
    have z := isPool.2.1
    rw [← h, len4] at z
    exact absurd z (by decide)
  have apart41 : (a 4).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (a 4).toNat :=
    (i.apart 4 1 (by decide) (by decide)).resolve_left ne41
  have held : T.readU64 (a 4 + 72) = s.readU64 (a 4 + 72) := by
    have e : (a 4 + 72).toNat = (a 4).toNat + 72 := plus (by simp; omega)
    have : extent = 10328 := rfl
    exact (xT.r64 (by omega) (by omega)).trans (u20.r64 (by omega) (by omega))
  have header (k : UInt64) (h : k.toNat < 10) : readPubkey T (a k + 8) = readPubkey s (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    have far : (a k).toNat + 40 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
        (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (a k).toNat + 8 := by
      have : extent = 10328 := rfl
      rcases i.apart k 1 h (by decide) with x | x | x
      · change a k = a 1 at x
        rw [x]; omega
      · change (a k).toNat + extent ≤ (a 1).toNat at x
        omega
      · change (a 1).toNat + extent ≤ (a k).toNat at x
        omega
    exact (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans (u20.key (by omega) (by omega))
  have word (off v : UInt64) (m : (off, v) ∈ _) : F.readU64 (ask + off) = v := hasF.get m
  have headerF (k : UInt64) (h : k.toNat < 10) : readPubkey F (a k + 8) = readPubkey s (a k + 8) := by
    have ak := big k h
    have e : (a k + 8).toNat = (a k).toNat + 8 := plus (by simp; omega)
    exact (keyF _ (by omega) (by omega)).trans (header k h)
  have progF : readPubkey F program = readPubkey s program := (keyF _ (by omega) (by omega)).trans progT
  have heldF : F.readU64 (a 4 + 72) = s.readU64 (a 4 + 72) := by
    have e : (a 4 + 72).toNat = (a 4).toNat + 72 := plus (by simp; omega)
    exact (keepF _ (by omega) (by omega)).trans held
  have other : readPubkey F (a 9 + 8) ≠ readPubkey s program := by
    rw [headerF 9 (by decide)]
    change readPubkey s (s.readU64 (arr + 8 * 9) + 8) ≠ _
    rw [csys]; exact fun h => sys h.symm
  let A : UInt64 → Prop := fun x => (x = a 0 ∨ x = a 1 ∨ x = a 5 ∨ x = a 6 ∨ x = a 8 ∨ x = a 9) ∨ x = program - 8 ∨ x = data - 7
  have clearA (x : UInt64) (hx : A x) : Clear s arr 10 x := by
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl
    · exact i.clear 0 (by decide)
    · exact i.clear 1 (by decide)
    · exact i.clear 5 (by decide)
    · exact i.clear 6 (by decide)
    · exact i.clear 8 (by decide)
    · exact i.clear 9 (by decide)
    · exact e78 ▸ dp.clear
    · exact dd.clear
  have two {x : UInt64} (c : Clear s arr 10 x) : Aside (a 0) x ∧ Aside (a 4) x := ⟨c 0 (by decide), c 4 (by decide)⟩
  have four {x : UInt64} (c : Clear s arr 10 x) : ∀ y ∈ [a 5, a 7, a 3, a 0], Aside y x := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c 5 (by decide), c 7 (by decide), c 3 (by decide), c 0 (by decide)⟩
  have kA : AddressesKept s A := fun m inv x hx => by
    rcases hx with h | h | h
    · exact keys m inv x h
    · exact dp.kept m inv x (h.trans e78.symm)
    · exact dd.kept m inv x h
  have made := request_created (t := F) (ask := ask) (key := readPubkey s program) (A := A) (W := fun x => x = a 1)
    (user := a 0) (system := a 9) (request := a 4) (program := program) (fund := fd)
    (by have := rF.room; omega) spF w152
    (word Ask.user (a 0) (by member)) (word Ask.system (a 9) (by member)) (word Ask.request (a 4) (by member))
    (word Ask.program program (by member)) (word Ask.fund fd (by member))
    (in' 0 (by decide)) (in' 9 (by decide)) (in' 4 (by decide)) preg other (kA.of hdF)
    (Or.inl (by simp)) (Or.inr (Or.inl rfl)) (fun x h => two (h ▸ i.clear 1 (by decide))) (fun x m _ => two (clearA x m))
  rw [heldF, progF, d23] at made
  refine Runs.part made.1 fun x c1 e1 => ?_
  obtain ⟨r1, l1, -⟩ := made.2 x c1 e1
  have r600 : Ran 1312 s c1 := rF.trans r1
  have hdc : c1.cpiHandler = s.cpiHandler := l1.handler.trans hdF
  refine .next fun sh1 c0 k30 => ?_
  obtain ⟨e30, z30⟩ := load64_ok.mp k30
  rw [z30]
  have d30 : sh1 = amount := by
    have dk : readPubkey c1 (data - 7 + 8) = readPubkey s (data - 7 + 8) := by
      have e : (data - 7 + 8).toNat = (data - 7).toNat + 8 := plus (by simp; omega)
      have far : (data - 7).toNat + 40 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat ∨
          (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (data - 7).toNat + 8 := by
        have : extent = 10328 := rfl
        have y : (data - 7).toNat + extent ≤ (a 1).toNat ∨ (a 1).toNat + extent ≤ (data - 7).toNat := dd.apart 1 (by decide)
        generalize (data - 7).toNat = d7 at y d8 ⊢
        omega
      have far2 : (data - 7 + 8).toNat + 32 ≤ ask.toNat + 112 ∨ ask.toNat + 120 ≤ (data - 7 + 8).toNat := by
        right; generalize (data - 7).toNat = d7 at e d8; omega
      have toT : readPubkey T (data - 7 + 8) = readPubkey s (data - 7 + 8) :=
        (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans
          (u20.key (by generalize (data - 7).toNat = d7 at e d8; omega) (by generalize (data - 7).toNat = d7 at e d8; omega))
      exact (l1.named (data - 7) (Or.inr (Or.inr rfl)) dd.region).trans ((keyF _ far2 (by
        generalize (data - 7).toNat = d7 at e d8; omega)).trans toT)
    exact e30.trans (data_same dk).1
  rw [d30]
  refine next_arr i r600 (j := 8) (by decide) <| next_arr i r600 (j := 5) (by decide) <| next_arr i r600 (j := 7) (by decide) <|
    next_arr i r600 (j := 3) (by decide) <| next_arr i r600 (j := 0) (by decide) ?_
  have c1low := r600.low; have c1room := r600.room
  have moved := token_runs (token := a 8) (source := a 5) (mint := a 7) (dest := a 3) (authority := a 0) (amount := amount) (s := c1)
    (M := fun _ => True) (by omega) (by omega) ⟨in' 5 (by decide), in' 7 (by decide), in' 3 (by decide), in' 0 (by decide)⟩ (fun _ _ => trivial)
  rw [show (fun (m : UInt64 → UInt8) (inv : CpiInvocation) => Asks ⟨a 8, a 5, a 7, a 3, a 0, amount⟩ m inv ∧ True) =
    Asks ⟨a 8, a 5, a 7, a 3, a 0, amount⟩ from by funext m inv; exact propext (and_iff_left trivial)] at moved
  refine Runs.part (l := []) moved.1 fun y c2 e2 => ?_
  obtain ⟨r2, l2, -⟩ := moved.2 y c2 e2
  have hd2 : c2.cpiHandler = c1.cpiHandler := moved.1.handler e2
  refine ⟨.quiet (quiet _ _), fun z f ef => ?_⟩
  have l12 := l2 hd2 (readPubkey s program) A (fun x => x = a 1) (near (in' 8 (by decide)) (by omega)).1
    (by
      rw [l1.named (a 8) (Or.inl (by simp)) (in' 8 (by decide)), headerF 8 (by decide)]
      change readPubkey s (s.readU64 (arr + 8 * 8) + 8) ≠ _
      rw [show readPubkey s (s.readU64 (arr + 8 * 8) + 8) = tokenProgram from checks.token]
      exact fun h => ids.2 h.symm) (kA.of hdc) (fun x h => four (h ▸ i.clear 1 (by decide))) (fun x m _ => four (clearA x m))
  have word2 (off v : UInt64) (l : off.toNat ≤ 144) (e : F.readU64 (ask + off) = v) : c2.readU64 (ask + off) = v := by
    have eo : (ask + off).toNat = ask.toNat + off.toNat := plus (by omega)
    have := r1.low
    exact (r2.r64 (by omega) (by omega)).trans ((r1.r64 (by omega) (by omega)).trans e)
  have preq : c2.readU64 (ask + Ask.request) = a 4 := word2 _ _ (by decide) (word Ask.request (a 4) (by member))
  have ppool : c2.readU64 (ask + Ask.pool) = a 1 := word2 _ _ (by decide) (word Ask.pool (a 1) (by member))
  have puser : c2.readU64 ask = a 0 := by
    have h := word2 Ask.user (a 0) (by decide) (word Ask.user (a 0) (by member))
    rwa [show ask + Ask.user = ask from UInt64.add_zero ask] at h
  have pquote : c2.readU64 (ask + Ask.quoteAcc) = a 6 := word2 _ _ (by decide) (word Ask.quoteAcc (a 6) (by member))
  have pshare : c2.readU64 (ask + Ask.shareAcc) = a 5 := word2 _ _ (by decide) (word Ask.shareAcc (a 5) (by member))
  have beside (k : UInt64) (h : k.toNat < 10) : Beside c2 (a k) (a 4) := by
    refine ⟨in' k h, ?_⟩
    rcases i.apart k 4 h (by decide) with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  obtain ⟨rec, wr⟩ := written ef (by omega) (by rw [preq]; exact in' 4 (by decide)) (by rw [ppool, preq]; exact beside 1 (by decide))
    (by rw [puser, preq]; exact beside 0 (by decide)) (by rw [pquote, preq]; exact beside 6 (by decide))
    (by rw [pshare, preq]; exact beside 5 (by decide))
  have key (k : UInt64) (h : k.toNat < 10) (m : A (a k)) : readPubkey c2 (a k + 8) = readPubkey s (a k + 8) :=
    (l12.named (a k) m (in' k h)).trans ((l1.named (a k) m (in' k h)).trans (headerF k h))
  rw [preq, ppool, puser, pquote, pshare, key 1 (by decide) (Or.inl (by simp)), key 0 (by decide) (Or.inl (by simp)),
    key 6 (by decide) (Or.inl (by simp)), key 5 (by decide) (Or.inl (by simp))] at rec
  rw [preq] at wr
  have bumpF : F.readU64 (ask + Ask.bump) = b := word Ask.bump b (by member)
  rw [word2 Ask.bump b (by decide) bumpF,
    word2 Ask.kind kindRedemption (by decide) (word Ask.kind kindRedemption (by member)),
    word2 Ask.flags fl (by decide) (word Ask.flags fl (by member)),
    show c2.readU32 (ask + Ask.nonce) = s.readU32 (data + 22) by
      rw [half, word2 Ask.nonce (s.readU32 (data + 22)).toUInt64 (by decide) (word _ _ (by member))]; simp,
    show c2.readU32 (ask + Ask.lot) = s.readU32 (data + 18) by
      rw [half, word2 Ask.lot (s.readU32 (data + 18)).toUInt64 (by decide) (word _ _ (by member))]; simp,
    word2 Ask.amount (s.readU64 (data + 1)) (by decide) (word _ _ (by member)),
    word2 Ask.minOut (s.readU64 (data + 9)) (by decide) (word _ _ (by member)),
    word2 Ask.maxForfeit (s.readU64 (data + 26)) (by decide) (word _ _ (by member)),
    show kindRedemption.toUInt8 = 1 from rfl] at rec
  refine ⟨checks, ⟨len4, key4⟩, ?_, b.toUInt8, rec⟩
  -- the counter of the pool stays as `raise` left it
  have a1own : readPubkey T (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    refine (key_same (by omega) fun y ly hy => xT.mem y (by omega)).trans ((u20.key (by omega) (by omega)).trans isPool.1)
  have a1F : readPubkey F (a 1 + 40) = readPubkey s program := by
    have e : (a 1 + 40).toNat = (a 1).toNat + 40 := plus (by simp; omega)
    have e4 : extent = 10328 := rfl
    exact (keyF _ (by omega) (by omega)).trans a1own
  have k1 := l1.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdF) a1F
  have k2 := l12.kept (a 1) (in' 1 (by decide)) rfl (sh.of hdc) ((k1.owner a1big.2).trans a1F)
  have far : (a 1 + 88 + Pool.pendingRedeemShares).toNat + 8 ≤ (a 4 + 88).toNat ∨
      (a 4 + 88).toNat + 208 ≤ (a 1 + 88 + Pool.pendingRedeemShares).toNat := by
    have e : (a 4 + 88).toNat = (a 4).toNat + 88 := plus (by simp; omega)
    have : extent = 10328 := rfl
    omega
  have atF : F.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = T.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
    keepF _ (by omega) (by omega)
  have last : f.readU64 (a 1 + 88 + Pool.pendingRedeemShares) = T.readU64 (a 1 + 88 + Pool.pendingRedeemShares) :=
    (wr.r64 far (by omega)).trans ((k2.word a1big.2 (by decide)).trans ((k1.word a1big.2 (by decide)).trans atF))
  change (f.readU64 (a 1 + 88 + Pool.pendingRedeemShares)).toNat = _
  rw [last, eT, SvmState.readU64_writeU64_same]
  exact fits

theorem Input.fewer {s : SvmState} {arr : UInt64} {n m : Nat} (i : Input s arr n) (h : m ≤ n) : Input s arr m :=
  ⟨i.low, by have := i.high; omega, fun k l => i.acc k (by omega), fun k j l o => i.apart k j (by omega) (by omega)⟩

/-- The one check that only a request with a lot makes before the pool: position 10 is writable. -/
theorem writable_guard {l : List Calls} {P : SvmState → Prop} {s : SvmState} {arr : UInt64} {n : Nat} {c : Prop} [Decidable c]
    {M : SolanaM Unit} (k : c → 10 < n) (j : Input s arr n) (h : Runs l P M s) :
    Runs l P (if c then (acc arr 10 >>= fun x => Wrapper.requireWritable x >>= fun _ => M) else M) s := by
  by_cases y : c
  · rw [ite_eq_left y]
    refine next_arr j (Uses.refl s).ran (j := 10) (by have := k y; simpa using this) <| .next fun _ t w => ?_
    have : Reads (Wrapper.requireWritable (s.readU64 (arr + 8 * 10))) := by only_reads [Wrapper.requireWritable]
    obtain rfl := reads w
    exact h
  · rw [ite_eq_right y]; exact h

/-- **The front half of RequestRedeem**, the same with and without a lot: the checks, the block on the stack with what the
    request is made of, and the free request address. What is left to run is handed to `rest`. -/
theorem redeem_front {arr data program : UInt64} {s : SvmState} {n : Nat} {l : List Calls} {P : SvmState → Prop} (j : Input s arr n)
    (ten : 10 ≤ n) (eleven : ((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0) = true → 11 ≤ n)
    (room : 4096 ≤ s.stackSp.toNat) (nd : Near s data)
    (rest : ∀ (ask b : UInt64) (t20 : SvmState), RedeemChecks s program data (fun i => s.readU64 (arr + 8 * i)) →
      s.readU64 (s.readU64 (arr + 8 * 4) + 80) = 0 → readPubkey s (s.readU64 (arr + 8 * 4) + 40) = ⟨0, 0, 0, 0⟩ →
      Uses 600 s t20 → t20.stackSp.toNat ≤ ask.toNat → ask.toNat + 144 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ ask.toNat + 328 →
      t20.cpiHandler = s.cpiHandler →
      Has t20 ask [(Ask.bump, b), (Ask.maxForfeit, s.readU64 (data + 26)), (Ask.lot, (s.readU32 (data + 18)).toUInt64), (Ask.flags, (s.readU8 (data + 17)).toUInt64), (Ask.kind, kindRedemption), (Ask.nonce, (s.readU32 (data + 22)).toUInt64), (Ask.system, s.readU64 (arr + 8 * 9)), (Ask.shareAcc, s.readU64 (arr + 8 * 5)), (Ask.quoteAcc, s.readU64 (arr + 8 * 6)), (Ask.minOut, s.readU64 (data + 9)), (Ask.amount, s.readU64 (data + 1)), (Ask.program, program), (Ask.request, s.readU64 (arr + 8 * 4)), (Ask.pool, s.readU64 (arr + 8 * 1)), (Ask.user, s.readU64 (arr + 8 * 0))] →
      Runs l P (do
        if (s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0 then openWithLot ask (s.readU64 (arr + 8 * 1) + 88) data (← acc arr 10)
        else openWithoutLot ask (s.readU64 (arr + 8 * 1) + 88) data
        let shares ← loadU64 data 1
        tokenTransferChecked (← acc arr 8) (← acc arr 5) (← acc arr 7) (← acc arr 3) (← acc arr 0) shares 6
        writeRequest ask) t20) :
    Runs l P (requestRedeem arr data program) s := by
  have i : Input s arr 10 := Input.fewer j ten
  let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h1 := i.low; have h2 := i.high
  have in' (k : UInt64) (h : k.toNat < 10) : Account (a k) := i.acc k h
  have top : s.stackSp.toNat < ACC_MEM_LO.toNat := by omega
  unfold requestRedeem startAsk
  simp only [bind_next]
  refine .next fun fb t0 k0 => ?_
  obtain ⟨e0, z0⟩ := load8_ok.mp k0
  subst t0
  rw [e0]
  generalize hfl : (s.readU8 (data + 17)).toUInt64 = fl at eleven rest ⊢
  refine .next fun _ t1 k1 => ?_
  obtain ⟨e1, signed⟩ := asker_ok k1
  subst t1
  refine writable_guard (c := (fl &&& flagNoLock == 0) = true) (fun c => by have := eleven c; omega) j ?_
  refine next_arr i (Uses.refl _).ran (by decide) <| .next fun pp t1 k2 => ?_
  obtain ⟨rfl, u1, isPool⟩ := pool_ok k2 (by omega)
  refine .next fun _ t2 k3 => ?_
  have z := checkRedeem_ok k3
  dsimp only at z
  obtain ⟨e2, c⟩ := z
  subst t2
  refine .next fun ask t3 al => ?_
  have q1 := u1.room; have q1' := u1.low
  obtain ⟨ea, esp, ua⟩ := alloc_ok al (by decide) (by change 144 ≤ _; omega)
  have n144 : Ask.block.toNat = 144 := rfl
  rw [n144] at ea
  obtain ⟨cm, ce, csm, ct, csys, camt, cact, csa, cun, cqa⟩ := c
  have big (k : UInt64) (h : k.toNat < 10) : ACC_MEM_LO.toNat ≤ (a k).toNat ∧ (a k).toNat < 2 ^ 62 := in' k h
  have p88 : (a 1 + 88).toNat = (a 1).toNat + 88 := by
    have := big 1 (by decide)
    exact plus (by simp; omega)
  have u3 := u1.trans ua
  have base : t3.stackSp.toNat = ask.toNat := congrArg UInt64.toNat esp
  have above : ask.toNat + 144 ≤ s.stackSp.toNat := by omega
  have w152 : ask.toNat + 152 < ACC_MEM_LO.toNat := by omega
  have w : ask.toNat + 152 < 2 ^ 64 := by omega
  have low : s.stackSp.toNat ≤ ask.toNat + 328 := by omega
  refine .next fun _ t4 k4 => ?_
  obtain ⟨u4, sp4⟩ := time_uses k4 u3 (by omega) above top
  have sp4' : t4.stackSp.toNat ≤ ask.toNat := by omega
  have hd4 : t4.cpiHandler = s.cpiHandler := by
    rw [handler_ok k4, handler_ok al, handler_ok k3, handler_ok k2, handler_ok k1]
  refine next_arr i u4.ran (j := 0) (by decide) ?_
  refine next_put u4 (Has.nil t4 ask) w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t5 u5 c5 sp5' h5 => ?_
  have hd5 : t5.cpiHandler = s.cpiHandler := c5.trans hd4
  have sp5 : t5.stackSp.toNat ≤ ask.toNat := by rw [sp5']; exact sp4'
  refine next_arr i u5.ran (j := 1) (by decide) ?_
  refine next_put u5 h5 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t6 u6 c6 sp6' h6 => ?_
  have hd6 : t6.cpiHandler = s.cpiHandler := c6.trans hd5
  have sp6 : t6.stackSp.toNat ≤ ask.toNat := by rw [sp6']; exact sp5
  refine next_arr i u6.ran (j := 4) (by decide) ?_
  refine next_put u6 h6 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t7 u7 c7 sp7' h7 => ?_
  have hd7 : t7.cpiHandler = s.cpiHandler := c7.trans hd6
  have sp7 : t7.stackSp.toNat ≤ ask.toNat := by rw [sp7']; exact sp6
  refine next_put u7 h7 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t8 u8 c8 sp8' h8 => ?_
  have hd8 : t8.cpiHandler = s.cpiHandler := c8.trans hd7
  have sp8 : t8.stackSp.toNat ≤ ask.toNat := by rw [sp8']; exact sp7
  refine .next fun x9 v9 l9 => ?_
  obtain ⟨e9, rfl⟩ := load64_ok.mp l9
  have d9 : x9 = s.readU64 (data + 1) := e9.trans (u8.word nd (by decide))
  rw [d9]
  refine next_put u8 h8 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t9 u9 c9 sp9' h9 => ?_
  have hd9 : t9.cpiHandler = s.cpiHandler := c9.trans hd8
  have sp9 : t9.stackSp.toNat ≤ ask.toNat := by rw [sp9']; exact sp8
  refine .next fun x10 v10 l10 => ?_
  obtain ⟨e10, rfl⟩ := load64_ok.mp l10
  have d10 : x10 = s.readU64 (data + 9) := e10.trans (u9.word nd (by decide))
  rw [d10]
  refine next_put u9 h9 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t10 u10 c10 sp10' h10 => ?_
  have hd10 : t10.cpiHandler = s.cpiHandler := c10.trans hd9
  have sp10 : t10.stackSp.toNat ≤ ask.toNat := by rw [sp10']; exact sp9
  refine next_arr i u10.ran (j := 6) (by decide) ?_
  refine next_put u10 h10 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t11 u11 c11 sp11' h11 => ?_
  have hd11 : t11.cpiHandler = s.cpiHandler := c11.trans hd10
  have sp11 : t11.stackSp.toNat ≤ ask.toNat := by rw [sp11']; exact sp10
  refine next_arr i u11.ran (j := 5) (by decide) ?_
  refine next_put u11 h11 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t12 u12 c12 sp12' h12 => ?_
  have hd12 : t12.cpiHandler = s.cpiHandler := c12.trans hd11
  have sp12 : t12.stackSp.toNat ≤ ask.toNat := by rw [sp12']; exact sp11
  refine next_arr i u12.ran (j := 9) (by decide) ?_
  refine next_put u12 h12 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t13 u13 c13 sp13' h13 => ?_
  have hd13 : t13.cpiHandler = s.cpiHandler := c13.trans hd12
  have sp13 : t13.stackSp.toNat ≤ ask.toNat := by rw [sp13']; exact sp12
  refine .next fun x14 v14 l14 => ?_
  obtain ⟨e14, rfl⟩ := load32_ok.mp l14
  have d14 : x14 = s.readU32 (data + 22) := by
    rw [e14, half, half, u13.word nd (by decide)]
  rw [d14]
  refine next_put u13 h13 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t14 u14 c14 sp14' h14 => ?_
  have hd14 : t14.cpiHandler = s.cpiHandler := c14.trans hd13
  have sp14 : t14.stackSp.toNat ≤ ask.toNat := by rw [sp14']; exact sp13
  refine next_put u14 h14 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t15 u15 c15 sp15' h15 => ?_
  have hd15 : t15.cpiHandler = s.cpiHandler := c15.trans hd14
  have sp15 : t15.stackSp.toNat ≤ ask.toNat := by rw [sp15']; exact sp14
  refine next_put u15 h15 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t16 u16 c16 sp16' h16 => ?_
  have hd16 : t16.cpiHandler = s.cpiHandler := c16.trans hd15
  have sp16 : t16.stackSp.toNat ≤ ask.toNat := by rw [sp16']; exact sp15
  refine .next fun x17 v17 l17 => ?_
  obtain ⟨e17, rfl⟩ := load32_ok.mp l17
  have d17 : x17 = s.readU32 (data + 18) := by
    rw [e17, half, half, u16.word nd (by decide)]
  rw [d17]
  refine next_put u16 h16 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t17 u17 c17 sp17' h17 => ?_
  have hd17 : t17.cpiHandler = s.cpiHandler := c17.trans hd16
  have sp17 : t17.stackSp.toNat ≤ ask.toNat := by rw [sp17']; exact sp16
  refine .next fun x19 v19 l19 => ?_
  obtain ⟨e19, rfl⟩ := load64_ok.mp l19
  have d19 : x19 = s.readU64 (data + 26) := e19.trans (u17.word nd (by decide))
  rw [d19]
  refine next_put u17 h17 w (by decide) (by disjoint) (by change _ ≤ ask.toNat + 368; omega) above fun t19 u19 c19 sp19' h19 => ?_
  have hd19 : t19.cpiHandler = s.cpiHandler := c19.trans hd17
  have sp19 : t19.stackSp.toNat ≤ ask.toNat := by rw [sp19']; exact sp17
  refine .next fun _ t20 k20 => ?_
  have q4 := u19.room; have q4' := u19.low
  have req19 : t19.readU64 (ask + 16) = a 4 := h19.get (off := Ask.request) (v := a 4) (by member)
  obtain ⟨⟨v, b, e20, usv⟩, len0, own0⟩ := request_free k20 (by omega) sp19 w152 (by rw [req19]; exact in' 4 (by decide))
  have a4big := big 4 (by decide)
  have a1big := big 1 (by decide)
  have len4 : s.readU64 (a 4 + 80) = 0 := by
    have e : (a 4 + 80).toNat = (a 4).toNat + 80 := plus (by simp; omega)
    rw [req19, u19.r64 (by omega) (by omega)] at len0
    exact len0
  have key4 : readPubkey s (a 4 + 40) = ⟨0, 0, 0, 0⟩ := by
    have e : (a 4 + 40).toNat = (a 4).toNat + 40 := plus (by simp; omega)
    rw [req19, u19.key (by omega) (by omega)] at own0
    exact own0
  have hv : v.writeU64 (ask + 120) b = t20 := e20.symm
  have e120 : (ask + 120).toNat = ask.toNat + 120 := plus (n := 120) (by simp; omega)
  have x20 := wrote64 v (p := ask + 120) (v := b) (by omega)
  have u20 : Uses 600 s t20 := by
    rw [e20]
    exact ((u19.trans usv).wrote x20 (by omega))
  have hd20 : t20.cpiHandler = s.cpiHandler := (handler_ok k20).trans hd19
  have sp20 : t20.stackSp.toNat ≤ ask.toNat := by
    rw [e20, x20.sp]
    exact Nat.le_trans usv.low sp19
  have h20 := Has.put (off := Ask.bump) (v := b) (h19.keep w fun x lx hx => usv.mem x (by have := sp19; omega)) w (by decide) (by disjoint)
  change Has (v.writeU64 (ask + 120) b) ask _ at h20
  rw [← e20] at h20
  have same (k : UInt64) (l : k.toNat < 10) : t1.readU64 (arr + 8 * k) = s.readU64 (arr + 8 * k) := i.same u1.ran k l
  have n (k : UInt64) (l : k.toNat < 10) := near (in' k l) top
  have name (k o : UInt64) (l : k.toNat < 10) (lo : o.toNat ≤ 4096) : readPubkey t1 (a k + o) = readPubkey s (a k + o) := u1.name (n k l).1 lo
  have field (k o : UInt64) (l : k.toNat < 10) (lo : o.toNat ≤ 4096) : readPubkey t1 (a k + 88 + o) = readPubkey s (a k + 88 + o) := u1.name (n k l).2 lo
  have checks : RedeemChecks s program data a := by
    rw [same 2 (by decide)] at cm cact
    rw [same 3 (by decide)] at ce
    rw [same 7 (by decide)] at csm csa
    rw [same 8 (by decide)] at ct
    rw [same 9 (by decide)] at csys
    rw [same 5 (by decide)] at csa cun
    rw [same 6 (by decide)] at cqa
    rw [same 0 (by decide)] at cqa csa
    change readPubkey t1 (a 2 + 8) = readPubkey t1 (a 1 + 88 + Pool.market) at cm
    change readPubkey t1 (a 3 + 8) = readPubkey t1 (a 1 + 88 + Pool.shareEscrow) at ce
    change readPubkey t1 (a 7 + 8) = readPubkey t1 (a 1 + 88 + Pool.shareMint) at csm
    change readPubkey t1 (a 8 + 8) = tokenProgram at ct
    change readPubkey t1 (a 9 + 8) = ⟨0, 0, 0, 0⟩ at csys
    change readPubkey t1 (a 2 + 40) = coreProgram ∧ t1.readU8 (a 2 + 88 + Mkt.status) = 0 at cact
    change readPubkey t1 (a 5 + 40) = tokenProgram ∧ readPubkey t1 (a 5 + 88) = readPubkey t1 (a 7 + 8) ∧
      readPubkey t1 (a 5 + 88 + Tok.owner) = readPubkey t1 (a 0 + 8) at csa
    change t1.readU32 (a 5 + 88 + Tok.delegate) = 0 ∧ t1.readU32 (a 5 + 88 + Tok.closeAuthority) = 0 at cun
    change readPubkey t1 (a 6 + 40) = tokenProgram ∧ readPubkey t1 (a 6 + 88) = quoteMint ∧
      readPubkey t1 (a 6 + 88 + Tok.owner) = readPubkey t1 (a 0 + 8) at cqa
    rw [name 2 8 (by decide) (by decide), field 1 Pool.market (by decide) (by decide)] at cm
    rw [name 3 8 (by decide) (by decide), field 1 Pool.shareEscrow (by decide) (by decide)] at ce
    rw [name 7 8 (by decide) (by decide), field 1 Pool.shareMint (by decide) (by decide)] at csm
    rw [name 8 8 (by decide) (by decide)] at ct
    rw [name 9 8 (by decide) (by decide)] at csys
    rw [u1.word nd (by decide)] at camt
    rw [name 2 40 (by decide) (by decide), u1.byte (n 2 (by decide)).2 (by decide)] at cact
    rw [name 5 40 (by decide) (by decide), name 5 88 (by decide) (by decide), name 7 8 (by decide) (by decide),
      field 5 Tok.owner (by decide) (by decide), name 0 8 (by decide) (by decide)] at csa
    rw [name 6 40 (by decide) (by decide), name 6 88 (by decide) (by decide),
      field 6 Tok.owner (by decide) (by decide), name 0 8 (by decide) (by decide)] at cqa
    rw [half, half, u1.word (n 5 (by decide)).2 (by decide), u1.word (n 5 (by decide)).2 (by decide), ← half, ← half] at cun
    exact ⟨signed, isPool, cm, ce, csm, ct, csys, camt, cact, csa, cun, cqa⟩
  exact rest ask b t20 checks len4 key4 u20 sp20 above low hd20 h20

/-- **RequestRedeem without a lot.** With flag bit 2 (`NoLock`) set in byte 17 of the data, on success it gives the orders
    that create the request account and then one order of the Token program: the named shares from the account at position
    5 to the pool's share escrow, on the signature of the account at position 0. The record that it leaves holds what the
    signed instruction and these accounts name. -/
theorem request_redeem_unlocked {arr data program : UInt64} {s : SvmState} (i : Input s arr 10) (room : 4096 ≤ s.stackSp.toNat)
    (nd : Near s data) (dd : DataKept s data arr 10) (dp : DataKept s (program - 1) arr 10)
    (sh : Shields s (readPubkey s program) (s.readU64 (arr + 8 * 1)))
    (keys : AddressesKept s (fun x => x = s.readU64 (arr + 8 * 0) ∨ x = s.readU64 (arr + 8 * 1) ∨ x = s.readU64 (arr + 8 * 5) ∨
      x = s.readU64 (arr + 8 * 6) ∨ x = s.readU64 (arr + 8 * 8) ∨ x = s.readU64 (arr + 8 * 9)))
    (ids : DistinctIds (readPubkey s program)) (sys : readPubkey s program ≠ ⟨0, 0, 0, 0⟩)
    (noLock : (s.readU8 (data + 17)).toUInt64 &&& flagNoLock ≠ 0) :
    let a := fun i : UInt64 => s.readU64 (arr + 8 * i)
    Runs (creation (a 9) (a 0) (a 4) (s.readU64 (a 4 + 72)) (redeemTarget s data) requestSize (readPubkey s program) ++
        [Asks ⟨a 8, a 5, a 7, a 3, a 0, s.readU64 (data + 1)⟩])
      (fun t => Requested s t program data a (s.readU8 (data + 17)))
      (requestRedeem arr data program) s := by
  intro a
  have skip : ¬ ((s.readU8 (data + 17)).toUInt64 &&& flagNoLock == 0) = true := fun h => noLock (eq_of_beq h)
  have byte : ((s.readU8 (data + 17)).toUInt64).toUInt8 = s.readU8 (data + 17) := by simp
  refine redeem_front i (Nat.le_refl _) (fun c => absurd c skip) room nd fun ask b t20 checks len4 key4 u20 sp20 above low hd20 h20 => ?_
  rw [ite_eq_right skip, ← byte]
  exact redeem_rest i room nd dd dp sh keys ids sys checks len4 key4 u20 sp20 above low hd20 h20

end PerpUpG0003.LpRequests
