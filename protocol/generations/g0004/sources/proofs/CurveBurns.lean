/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  When the Token program burns the shares of a sale. That it answers a `Burn` as the runtime model's classic Token program does is the
  assumption `BurnAnswers`. Under it, a burn that the holder signed goes through if it can be made (`CanBurn`).
-/
import PerpUpG0004.TransferAccepts
import PerpUpG0004.CurveHandlers
import LeanSVM.Verify.ConstructiveTokenOpsAuto

set_option autoImplicit false
set_option maxRecDepth 4000

namespace PerpUpG0004.CurveBurns

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto PerpUpG0003.Steps PerpUpG0003.Payment PerpUpG0004.Wrapper
open PerpUpG0004.TokenTakes PerpUpG0004.TransferAccepts
open PerpUpG0004.LpSteps (Usable tokenProgram)

/-- **The Token program answers a `Burn`, nine bytes that begin with 8, as the runtime model's does.** -/
def BurnAnswers (h : VerifyCpiHandler) : Prop := ∀ m i, isSplTokenV1Inv m i → i.dataLen = 9 → m i.dataPtr = 8 → h m i = defaultCpiHandler m i

theorem BurnAnswers.of_policy {p : Pubkey} {h : VerifyCpiHandler} (r : CpiPolicyNested p h) : BurnAnswers h :=
  fun m i t _ o => r.1 m i (.inr ⟨t, by rw [o]; decide⟩)

/-- A burn of `amount` tokens of `mint` out of `source`, signed by `holder`. -/
structure Burn where
  token : UInt64
  source : UInt64
  mint : UInt64
  holder : UInt64
  amount : UInt64

/-- **A burn that can be made:** the account is an initialised one of the mint that the holder owns, neither frozen nor wrapped SOL,
    the holder is not its own delegate, and the account and the supply have the amount. -/
structure CanBurn (s : SvmState) (c : Burn) : Prop where
  token : readPubkey s (c.token + 8) = tokenProgram
  source : Usable s c.source (readPubkey s (c.mint + 8)) (readPubkey s (c.holder + 8))
  plain : s.readU32 (c.source + 88 + 109) = 0
  free : ¬ (s.readU32 (c.source + 88 + 72) = 1 ∧ readPubkey s (c.source + 88 + 76) = readPubkey s (c.holder + 8))
  mint : IsMint s c.mint
  enough : c.amount.toNat ≤ held s c.source
  supply : c.amount.toNat ≤ (s.readU64 (c.mint + 88 + 36)).toNat

def burnt (c : Burn) : List AccountView := [c.source, c.mint, c.holder]
def rows (c : Burn) : List MetaEntry := [(c.source, 1, 0), (c.mint, 1, 0), (c.holder, 0, 1)]

/-- Three different accounts of the instruction, each beside the others. -/
structure Three (s : SvmState) (c : Burn) : Prop where
  token : Account c.token
  all : ∀ a ∈ burnt c, Account a
  gap : ∀ a ∈ burnt c, ∀ b ∈ burnt c, a ≠ b → a.toNat + 160 ≤ b.toNat ∨ b.toNat + 160 ≤ a.toNat
  names : ((burnt c).map (accKey s)).Nodup
  small : s.readU64 (c.holder + 80) ≤ MAX_ACCOUNT_DATA_LEN

/-- The byte at `y` lies neither in the balance nor in the supply. -/
def Aside (c : Burn) (y : UInt64) : Prop :=
  (y.toNat < c.source.toNat + 152 ∨ c.source.toNat + 160 ≤ y.toNat) ∧ (y.toNat < c.mint.toNat + 124 ∨ c.mint.toNat + 132 ≤ y.toNat)

/-- The amount has left the balance and the supply. -/
structure Burnt (c : Burn) (s t : SvmState) : Prop where
  source : t.readU64 (c.source + 88 + 64) = s.readU64 (c.source + 88 + 64) - c.amount
  supply : t.readU64 (c.mint + 88 + 36) = s.readU64 (c.mint + 88 + 36) - c.amount

section
variable {s u : SvmState} {call : CpiCallArgs} {c : Burn} {ix : LeanSVM.ByteSlice}

/-- **The Token program burns** and changes nothing but the balance and the supply. `u` is the state of the call, `s` one with the same
    accounts. -/
theorem burns (can : CanBurn s c) (three : Three s c) (answers : BurnAnswers s.cpiHandler)
    (wire : CpiInvokeSpec s u call c.token ix (rows c) (burnt c)) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (code : u.mem ix.ptr = 8 ∧ memReadU64 u.mem (ix.ptr + 1) = c.amount) (len : ix.len = 9)
    (listed : (call.inv u).metasPtr ≠ 0)
    (writes : SplTokenSpecs.accCallerWritable s c.source = true ∧ SplTokenSpecs.accCallerWritable s c.mint = true)
    (signed : SplTokenSpecs.accCallerSigner s c.holder = true)
    (within : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (linked : u.linkedCalleeProgs = []) :
    Admitted s u call ∧ (∀ y, Aside c y → (s.cpiHandler u.mem (call.inv u)).2 y = u.mem y) ∧
      ∀ t, SignedCpiCallSpec call u t → Burnt c s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have above (x : UInt64) (h : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s.mem x := wire.above x (by omega)
  obtain ⟨aT, aA, gap, names, small⟩ := three
  have a1 := aA c.source (by simp [burnt]); have a2 := aA c.mint (by simp [burnt]); have a4 := aA c.holder (by simp [burnt])
  have at_ {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : (a + o).toNat = a.toNat + o.toNat := plus (by have := h.2; omega)
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have at2 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : (a + 88 + o).toNat = a.toNat + 88 + o.toNat := by
    have e := at_ h 88 (by decide)
    rw [plus (by have := h.2; omega), e, n88]
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have k8 {a : UInt64} (h : Account a) : readPubkey u (a + 8) = readPubkey s (a + 8) := by
    have := at_ h 8 (by decide); have := h.1; have := h.2
    exact key_same (by omega) fun x l _ => above x (by omega)
  have k40 {a : UInt64} (h : Account a) : readPubkey u (a + 40) = readPubkey s (a + 40) := by
    have := at_ h 40 (by decide); have := h.1; have := h.2
    exact key_same (by omega) fun x l _ => above x (by omega)
  have kd {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : readPubkey u (a + 88 + o) = readPubkey s (a + 88 + o) := by
    have := at2 h o l; have := h.1; have := h.2
    exact key_same (by omega) fun x l _ => above x (by omega)
  have w8 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : u.mem (a + 88 + o) = s.mem (a + 88 + o) := by
    have := at2 h o l; have := h.1
    exact above _ (by omega)
  have w64 {p : UInt64} (h : ACC_MEM_LO.toNat ≤ p.toNat) (l : p.toNat + 8 ≤ 2 ^ 64) : memReadU64 u.mem p = s.readU64 p :=
    readU64_eq_of_memEqRange (s1 := u) (s2 := s) (by exact l) fun x hx => above x (by have := hx.1; omega)
  have w32 {a : UInt64} (h : Account a) (o : UInt64) (l : o.toNat ≤ 4096) : memReadU32 u.mem (a + 88 + o) = s.readU32 (a + 88 + o) := by
    have := at2 h o l; have := h.1; have := h.2
    exact readU32_eq_of_memEqRange (s1 := u) (s2 := s) (by omega) fun x hx => above x (by have := hx.1; omega)
  let inv := call.inv u
  let si := expectedCpiInfo s call.infosPtr c.source
  let mi := expectedCpiInfo s (call.infosPtr + 56) c.mint
  let ai := expectedCpiInfo s (call.infosPtr + 56 + 56) c.holder
  have infos : inv.infos = [si, mi, ai] := wire.infos
  have metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat = [⟨c.source + 8, true, false⟩, ⟨c.mint + 8, true, false⟩,
      ⟨c.holder + 8, false, true⟩] := wire.metas
  have count : inv.metasLen.toNat = 3 := by
    have h := congrArg List.length metas
    rwa [decodeCpiMetas_length] at h
  have three_ : inv.metasLen = 3 := UInt64.toNat_inj.mp count
  have listed_ : (inv.metasPtr == 0) = false := beq_false_of_ne listed
  have key : inv.progKeyPtr = c.token + 8 := wire.programPtr
  have dat : inv.dataPtr = ix.ptr := wire.dataPtr
  have datLen : inv.dataLen = 9 := wire.dataLen.trans len
  have priv : inv.callerSlotPrivileges = s.callerSlotPrivileges := wire.privileges
  have n := names
  simp only [burnt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  obtain ⟨⟨n12, n14⟩, n24, -⟩ := n
  have nk {a b : AccountView} (ha : Account a) (hb : Account b) (n : accKey s a ≠ accKey s b) : memEq32 u.mem (a + 8) (b + 8) = false := by
    refine Bool.eq_false_iff.mpr fun e => n ?_
    have e := (memEq32_iff_readPubkey u _ _).mp e
    rwa [k8 ha, k8 hb] at e
  have m12 := nk a1 a2 n12; have m14 := nk a1 a4 n14; have m24 := nk a2 a4 n24
  have guard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by rw [three_, listed_]; decide
  have some_ : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by rw [three_, listed_]; decide
  have mk (a : UInt64) : memEq32 u.mem a a = true := (memEq32_iff_readPubkey u _ _).mpr rfl
  have resolved : resolveDefaultCpiInfos u.mem inv = some [si, mi, ai] := by
    unfold resolveDefaultCpiInfos
    rw [guard, metas, infos]
    simp only [Bool.false_eq_true, ↓reduceIte, resolveCpiMetaInfos, List.find?_cons, show si.keyPtr = c.source + 8 from rfl,
      show mi.keyPtr = c.mint + 8 from rfl, show ai.keyPtr = c.holder + 8 from rfl, mk, m12, m14, m24]
  have may {a : AccountView} (p : UInt64) (h : Account a) (w : SplTokenSpecs.accCallerWritable s a = true) :
      (cpiCallerPrivileges inv.callerSlotPrivileges u.mem (expectedCpiInfo s p a)).2 = true := by
    have := h.1; have := h.2
    rw [priv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u) (acc := a) rfl rfl (by omega) (by omega) above]
    exact w
  have w0 : cpiCalleeIsWritable u.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    rw [may _ a1 writes.1, Bool.or_assoc, some_, metas]
    simp [show si.keyPtr = c.source + 8 from rfl, mk]
  have w1 : cpiCalleeIsWritable u.mem inv 1 mi = true := by
    unfold cpiCalleeIsWritable
    rw [may _ a2 writes.2, Bool.or_assoc, some_, metas]
    simp [show mi.keyPtr = c.mint + 8 from rfl, mk]
  have s2_ : cpiCalleeIsSigner u.mem inv 2 ai = true := by
    unfold cpiCalleeIsSigner
    have g : ((cpiCallerPrivileges inv.callerSlotPrivileges u.mem ai).1 ||
        cpiSignedBySeeds u.mem inv.callerProgramId ai.keyPtr inv.seedsPtr inv.seedsLen) = true := by
      have := a4.1; have := a4.2
      rw [priv, SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := s) (sPrep := u) (acc := c.holder) rfl rfl (by omega) (by omega) above]
      exact Bool.or_eq_true_iff.mpr (.inl signed)
    rw [some_, metas, g]
    simp [show ai.keyPtr = c.holder + 8 from rfl, mk]
  obtain ⟨tok, ⟨s1, s2, s3, s4, s5⟩, sp, sf, ⟨p1, p2, p3, -⟩, enough, supply⟩ := can
  have ok {p q : UInt64} (e : readPubkey u p = readPubkey u q) : memEq32 u.mem p q = true := (memEq32_iff_readPubkey u _ _).mpr e
  have kt : readPubkey u (c.token + 8) = tokenProgram := (k8 aT).trans tok
  have callIs : isSplTokenV1Inv u.mem inv := (isSplTokenV1Inv_iff_readPubkey u inv).mpr (by rw [key, kt]; rfl)
  have data1 : readPubkey u (c.source + 88) = readPubkey s (c.source + 88) := by
    have := kd a1 0 (by decide); rwa [UInt64.add_zero] at this
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n36 : (36 : UInt64).toNat = 36 := rfl
  have q1 := at2 a1 64 (by decide); have q2 := at2 a2 36 (by decide)
  have h1 := a1.2; have h2 := a2.2; have h1' := a1.1; have h2' := a2.1
  have b1 : memReadU64 u.mem (c.source + 88 + 64) = s.readU64 (c.source + 88 + 64) := w64 (by omega) (by omega)
  have b2 : memReadU64 u.mem (c.mint + 88 + 36) = s.readU64 (c.mint + 88 + 36) := w64 (by omega) (by omega)
  have g12 := gap _ (by simp [burnt] : c.source ∈ burnt c) _ (by simp [burnt] : c.mint ∈ burnt c) fun e => n12 (by rw [e])
  have amt : memReadU64 u.mem (inv.dataPtr + 1) = c.amount := by rw [dat]; exact code.2
  have o1 : memEq32 u.mem si.ownerPtr inv.progKeyPtr = true := ok (by rw [key]; exact (k40 a1).trans (s1.trans kt.symm))
  have o2 : memEq32 u.mem mi.ownerPtr inv.progKeyPtr = true := ok (by rw [key]; exact (k40 a2).trans (p1.trans kt.symm))
  have done := ConstructiveTokenOpsAuto.burn_handler_succeeds (mem := u.mem) (inv := inv) (src := si) (mint := mi) (auth := ai) (rest := [])
    callIs (by rw [datLen]; decide) (by rw [dat]; exact code.1) resolved w0 w1 s2_ o1 o2 s2 p2 ((w8 a2 45 (by decide)).trans p3)
    ((w8 a1 108 (by decide)).trans s5) ((w32 a1 109 (by decide)).trans sp) (ok (data1.trans (s3.trans (k8 a2).symm)))
    (ok ((kd a1 32 (by decide)).trans (s4.trans (k8 a4).symm)))
    (by
      refine Bool.eq_false_iff.mpr fun e => sf ?_
      obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp e
      refine ⟨(w32 a1 72 (by decide)).symm.trans (eq_of_beq e1), ?_⟩
      have e2 := (memEq32_iff_readPubkey u _ _).mp e2
      exact (kd a1 76 (by decide)).symm.trans (e2.trans (k8 a4)))
    (by rw [amt]; show _ ≤ (memReadU64 u.mem (c.source + 88 + 64)).toNat; rw [b1]; exact enough)
    (by rw [amt]; show _ ≤ (memReadU64 u.mem (c.mint + 88 + 36)).toNat; rw [b2]; exact supply)
  have d1 : si.dataPtr + 64 = c.source + 88 + 64 := rfl
  have d2 : mi.dataPtr + 36 = c.mint + 88 + 36 := rfl
  obtain ⟨new1, new2, out⟩ := ConstructiveTokenOpsAuto.twoWords (mem := u.mem) (p := si.dataPtr + 64) (q := mi.dataPtr + 36)
    (memReadU64 u.mem (si.dataPtr + 64) - memReadU64 u.mem (inv.dataPtr + 1)) (memReadU64 u.mem (mi.dataPtr + 36) - memReadU64 u.mem (inv.dataPtr + 1))
    (by rw [d1]; omega) (by rw [d2]; omega) (by unfold spansDisjoint; rw [d1, d2]; omega)
  generalize same : memWriteU64 (memWriteU64 u.mem (si.dataPtr + 64) _) (mi.dataPtr + 36) _ = prop at done new1 new2 out
  rw [amt, d1, b1] at new1
  rw [amt, d2, b2] at new2
  have byte (x : UInt64) (f1 : x.toNat < (c.source + 88 + 64).toNat ∨ (c.source + 88 + 64).toNat + 8 ≤ x.toNat)
      (f2 : x.toNat < (c.mint + 88 + 36).toNat ∨ (c.mint + 88 + 36).toNat + 8 ≤ x.toNat) : prop x = u.mem x :=
    out x (fun h => by have h1 : (c.source + 88 + 64).toNat ≤ _ := h.1; have h2 : _ < (c.source + 88 + 64).toNat + (8 : UInt64).toNat := h.2; omega)
      (fun h => by have h1 : (c.mint + 88 + 36).toNat ≤ _ := h.1; have h2 : _ < (c.mint + 88 + 36).toNat + (8 : UInt64).toNat := h.2; omega)
  have still {p : UInt64} (l : p.toNat + 8 ≤ 2 ^ 64) (f1 : p.toNat + 8 ≤ (c.source + 88 + 64).toNat ∨ (c.source + 88 + 64).toNat + 8 ≤ p.toNat)
      (f2 : p.toNat + 8 ≤ (c.mint + 88 + 36).toNat ∨ (c.mint + 88 + 36).toNat + 8 ≤ p.toNat) : memReadU64 prop p = memReadU64 u.mem p := by
    refine readU64_eq_of_memEqRange (s1 := { u with mem := prop }) (s2 := u) l fun x hx => ?_
    have h1 := hx.1; have h2 := hx.2
    exact byte x (by omega) (by omega)
  have ends := wire.infosEnd
  rw [show (burnt c).length = 3 from rfl] at ends
  have each : ∀ info ∈ inv.infos, info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧ memReadU64 u.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧ memReadU64 prop (info.lamportsPtr + 8) = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      memReadU64 prop (info.infoPtr + 16) = memReadU64 u.mem (info.infoPtr + 16) := by
    intro info m
    have m' := m
    rw [wire.infos] at m'
    obtain ⟨a, ma, e, l1, l2⟩ := CallRecord.info_of_mem _ _ wire.infosEnd m'
    rw [show (burnt c).length = 3 from rfl] at l2
    have ha := aA a ma
    have h1 := ha.1; have h2 := ha.2
    have e80 : info.lamportsPtr + 8 = a + 80 := by rw [e]; show a + 72 + 8 = a + 80; rw [UInt64.add_assoc]; rfl
    have e80' := at_ ha 80 (by decide)
    have n80 : (80 : UInt64).toNat = 80 := rfl
    have e16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := plus (by show _ + 16 < _; omega)
    have ln : info.dataLen = s.readU64 (a + 80) := by rw [e]; rfl
    have far {b o : UInt64} (vb : b ∈ burnt c) (ol : o.toNat ≤ 64) (e : (b + 88 + o).toNat = b.toNat + 88 + o.toNat) :
        (a + 80).toNat + 8 ≤ (b + 88 + o).toNat ∨ (b + 88 + o).toNat + 8 ≤ (a + 80).toNat := by
      by_cases q : a = b
      · subst q; omega
      · have := gap a ma b vb q; omega
    refine ⟨by rw [e80, ln, w64 (by omega) (by omega)], CallAccepted.lens_at _ _ m, ?_, by
      rw [e80]; exact still (by omega) (far (by simp [burnt]) (by decide) q1) (far (by simp [burnt]) (by decide) q2),
      still (by omega) (by omega) (by omega)⟩
    rw [ln]
    simp only [burnt, List.mem_cons, List.not_mem_nil, or_false] at ma
    rcases ma with rfl | rfl | rfl
    · rw [s2]; decide
    · rw [p2]; decide
    · exact small
  have result := (answers _ _ callIs datLen ((congrArg u.mem dat).trans code.1)).trans done
  refine ⟨fun _ => ⟨prop, ?_, result, ?_, ?_⟩, fun y f => ?_, fun t fine => ?_⟩
  · refine List.all_eq_true.mpr fun info h => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := each info (cpiActiveInfos_mem h)
    split
    · rfl
    · simp [cpiGrowthOk, h4, h5, ← h1, h2, h3]
  · dsimp only
    intro mode
    simp [cpiModeOf, linked] at mode
    cases mode
  · rw [cpiTotalDataIncrease_eq_zero_of_le _ _ _ _ (fun info h _ _ => by
      obtain ⟨-, h2, -, -, h5⟩ := each info (cpiActiveInfos_mem h)
      rw [h5, h2]; exact UInt64.le_refl _), UInt64.add_zero]
    exact ⟨UInt64.le_refl _, within⟩
  · obtain ⟨f1, f2⟩ := f
    exact (congrFun (congrArg Prod.snd result) y).trans (byte y (by omega) (by omega))
  · have h : u.cpiHandler = s.cpiHandler := wire.handler
    have e1 : si.dataLen.toNat = 165 := by rw [show si.dataLen = 165 from s2]; rfl
    have e2 : mi.dataLen.toNat = 82 := by rw [show mi.dataLen = 82 from p2]; rfl
    have p1 : si.dataPtr.toNat = c.source.toNat + 88 := at_ a1 88 (by decide)
    have p3 : mi.dataPtr.toNat = c.mint.toNat + 88 := at_ a2 88 (by decide)
    have r : (u.cpiHandler u.mem (call.inv u)).2 = prop := by rw [h]; exact congrArg Prod.snd result
    have f1 : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr si.keyPtr) = some si := by
      rw [show (call.inv u).infos = _ from infos]
      simp only [List.find?_cons, show si.keyPtr = c.source + 8 from rfl, mk]
    have f2 : (call.inv u).infos.find? (fun j => memEq32 u.mem j.keyPtr mi.keyPtr) = some mi := by
      rw [show (call.inv u).infos = _ from infos]
      simp only [List.find?_cons, show si.keyPtr = c.source + 8 from rfl, show mi.keyPtr = c.mint + 8 from rfl, mk, m12]
    exact ⟨writes_back fine (by omega) w0 f1 o1 (by omega) (by omega) (by omega) (by rw [r]; exact new1),
      writes_back fine (by omega) w1 f2 o2 (by omega) (by omega) (by omega) (by rw [r]; exact new2)⟩
end

/-- What the loader's setting gives a burn. -/
structure ReachBurn (s : SvmState) (c : Burn) : Prop where
  callers : ∀ a ∈ burnt c, CallerAccount s a
  slots : ∀ e ∈ rows c, AgaveAuto.CallerSlotConsistent s e.1 (e.2.1 != 0)
  writes : SplTokenSpecs.accCallerWritable s c.source = true ∧ SplTokenSpecs.accCallerWritable s c.mint = true
  signed : SplTokenSpecs.accCallerSigner s c.holder = true
  linked : s.linkedCalleeProgs = []
  baseline : s.cpiBaselineMem = none
  allocated : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC

/-- The three descriptions, written one after the other, are read back as the accounts stood at the start. -/
theorem burn_infos {token source mint holder amount b : UInt64} {s s3 s4 s5 s6 u : SvmState} (bound : b.toNat + 272 ≤ STACK_MEM_HI.toNat)
    (a1 : Account source) (a2 : Account mint) (a4 : Account holder) (i1 : writeAccountInfo (b + 88) source s3 = .ok () s4)
    (i2 : writeAccountInfo (b + 88 + 56) mint s4 = .ok () s5) (i3 : writeAccountInfo (b + 88 + 112) holder s5 = .ok () s6)
    (h3 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x)
    (late : ∀ x : UInt64, b.toNat + 88 ≤ x.toNat ∧ x.toNat < b.toNat + 256 → u.mem x = s6.mem x) :
    InfosReady s u (b + 88) (burnt ⟨token, source, mint, holder, amount⟩) := by
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have at_ (o : UInt64) (l : o.toNat ≤ 271) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b88 : (b + 88).toNat = b.toNat + 88 := at_ 88 (by decide)
  have b144 : (b + 88 + 56).toNat = b.toNat + 144 := by rw [UInt64.add_assoc]; exact at_ 144 (by decide)
  have b200 : (b + 88 + 112).toNat = b.toNat + 200 := by rw [UInt64.add_assoc]; exact at_ 200 (by decide)
  have y1 := (info_ i1 (by omega)).2
  have y2 := (info_ i2 (by omega)).2
  have y3 := (info_ i3 (by omega)).2
  have h4 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s4.mem x = s.mem x := (y1.mem x (by omega)).trans (h3 x l)
  have h5 (x : UInt64) (l : STACK_MEM_HI.toNat ≤ x.toNat) : s5.mem x = s.mem x := (y2.mem x (by omega)).trans (h4 x l)
  have k3 := read_back (info_ready i3 (by omega) a4 h5) fun x l => late x (by omega)
  have k2 := read_back (info_ready i2 (by omega) a2 h4) fun x l => (late x (by omega)).trans (y3.mem x (by omega))
  have k1 := read_back (info_ready i1 (by omega) a1 h3) fun x l => (late x (by omega)).trans ((y3.mem x (by omega)).trans (y2.mem x (by omega)))
  have q2 : b + 88 + 56 + 56 = b + 88 + 112 := by rw [UInt64.add_assoc (b + 88)]; rfl
  refine ⟨by simp [burnt]; omega, ?_⟩
  simp only [burnt, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, expectedCpiInfosList, q2]
  simp only [decodeCpiInfos, q2, List.cons.injEq, and_true] at k1 k2 k3 ⊢
  exact ⟨k1, k2, k3⟩

/-- Three entries of the list of accounts, as the call reads them in `u`. -/
theorem burn_entries {source mint holder b : UInt64} {d s1 s2 s3 u : SvmState} (bound : b.toNat + 272 < 2 ^ 64)
    (m1 : writeMeta (b + 40) source 1 0 d = .ok () s1) (m2 : writeMeta (b + 40 + 16) mint 1 0 s1 = .ok () s2)
    (m3 : writeMeta (b + 40 + 32) holder 0 1 s2 = .ok () s3)
    (late : ∀ x : UInt64, b.toNat + 40 ≤ x.toNat ∧ x.toNat < b.toNat + 88 → u.mem x = s3.mem x) :
    (memReadU64 u.mem (b + 40) = source + 8 ∧ u.mem (b + 40 + 8) = 1 ∧ u.mem (b + 40 + 9) = 0) ∧
      (memReadU64 u.mem (b + 40 + 16) = mint + 8 ∧ u.mem (b + 40 + 16 + 8) = 1 ∧ u.mem (b + 40 + 16 + 9) = 0) ∧
      memReadU64 u.mem (b + 40 + 32) = holder + 8 ∧ u.mem (b + 40 + 32 + 8) = 0 ∧ u.mem (b + 40 + 32 + 9) = 1 := by
  have at_ (o : UInt64) (l : o.toNat ≤ 271) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have b56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [UInt64.add_assoc]; exact at_ 56 (by decide)
  have b72 : (b + 40 + 32).toNat = b.toNat + 72 := by rw [UInt64.add_assoc]; exact at_ 72 (by decide)
  have x2 := (meta_ m2 (by omega)).2
  have x3 := (meta_ m3 (by omega)).2
  have keep {p a : UInt64} {w g : UInt8} {t t' : SvmState} (h : writeMeta p a w g t = .ok () t') (n : p.toNat + 16 < 2 ^ 64)
      (f : ∀ x : UInt64, p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 16 → u.mem x = t'.mem x) :
      memReadU64 u.mem p = a + 8 ∧ u.mem (p + 8) = w ∧ u.mem (p + 9) = g := by
    obtain ⟨g, -⟩ := entry_ok h n
    have p8 : (p + 8).toNat = p.toNat + 8 := plus (n := 8) (by simp; omega)
    have p9 : (p + 9).toNat = p.toNat + 9 := plus (n := 9) (by simp; omega)
    exact ⟨(read64_same (s := t') (t := u) (by omega) fun x h1 h2 => f x (by omega)).trans g.1, (f _ (by omega)).trans g.2.1, (f _ (by omega)).trans g.2.2⟩
  exact ⟨keep m1 (by omega) fun x l => (late x (by omega)).trans ((x3.mem x (by omega)).trans (x2.mem x (by omega))),
    keep m2 (by omega) fun x l => (late x (by omega)).trans (x3.mem x (by omega)), keep m3 (by omega) fun x l => late x (by omega)⟩

/-- **A burn signed by the holder is accepted** and changes nothing but new stack, the balance and the supply. -/
theorem burn_goes {token source mint holder amount : UInt64} {s : SvmState} (can : CanBurn s ⟨token, source, mint, holder, amount⟩)
    (three : Three s ⟨token, source, mint, holder, amount⟩) (reach : ReachBurn s ⟨token, source, mint, holder, amount⟩)
    (answers : BurnAnswers s.cpiHandler) (room : 272 < s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t, tokenBurn token source mint holder amount s = .ok () t ∧
      (∀ y, s.stackSp.toNat ≤ y.toNat → Aside ⟨token, source, mint, holder, amount⟩ y → t.mem y = s.mem y) ∧
      Burnt ⟨token, source, mint, holder, amount⟩ s t := by
  have lo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have a1 : Account source := three.all _ (by simp [burnt])
  have a2 : Account mint := three.all _ (by simp [burnt])
  have a4 : Account holder := three.all _ (by simp [burnt])
  obtain ⟨b, s0, al⟩ : ∃ b z, stackAlloc 272 s = .ok b z := ⟨_, _, rfl⟩
  have r0 : s0.mem = s.mem ∧ Rest { s with stackSp := b } s0 := by cases al; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, sp, us⟩ := alloc_ok al (by decide) (Nat.le_of_lt room)
  have n272 : (272 : UInt64).toNat = 272 := rfl
  rw [n272] at e us
  have at_ (o : UInt64) (l : o.toNat ≤ 271) : (b + o).toNat = b.toNat + o.toNat := plus (by omega)
  have b40 : (b + 40).toNat = b.toNat + 40 := at_ 40 (by decide)
  have b88 : (b + 88).toNat = b.toNat + 88 := at_ 88 (by decide)
  have b56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [UInt64.add_assoc]; exact at_ 56 (by decide)
  have b72 : (b + 40 + 32).toNat = b.toNat + 72 := by rw [UInt64.add_assoc]; exact at_ 72 (by decide)
  have b144 : (b + 88 + 56).toNat = b.toNat + 144 := by rw [UInt64.add_assoc]; exact at_ 144 (by decide)
  have b200 : (b + 88 + 112).toNat = b.toNat + 200 := by rw [UInt64.add_assoc]; exact at_ 200 (by decide)
  have b256 : (b + 256).toNat = b.toNat + 256 := at_ 256 (by decide)
  have b257 : (b + 256 + 1).toNat = b.toNat + 257 := by rw [UInt64.add_assoc]; exact at_ 257 (by decide)
  obtain ⟨d, ed⟩ : ∃ d, d = (s0.writeU8 (b + 256) 8).writeU64 (b + 256 + 1) amount := ⟨_, rfl⟩
  have wd : Wrote (b.toNat + 256) 9 s0 d := by
    rw [ed]; exact ((wrote8 _).wide (by omega) (by omega)).also ((wrote64 _ (by omega)).wide (by omega) (by omega))
  have od : OnlyMem s0 d := by rw [ed]; rfl
  have dat : d.readU8 (b + 256) = 8 ∧ d.readU64 (b + 256 + 1) = amount := by
    rw [ed]
    refine ⟨?_, SvmState.readU64_writeU64_same _ _ _⟩
    show SvmState.mem _ _ = _
    rw [(wrote64 _ (by omega)).mem _ (by omega)]; simp [SvmState.writeU8]
  obtain ⟨s1, m1⟩ : ∃ t, writeMeta (b + 40) source 1 0 d = .ok () t := ⟨_, rfl⟩
  obtain ⟨s2, m2⟩ : ∃ t, writeMeta (b + 40 + 16) mint 1 0 s1 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s3, m3⟩ : ∃ t, writeMeta (b + 40 + 32) holder 0 1 s2 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s4, i1⟩ : ∃ t, writeAccountInfo (b + 88) source s3 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s5, i2⟩ : ∃ t, writeAccountInfo (b + 88 + 56) mint s4 = .ok () t := ⟨_, rfl⟩
  obtain ⟨s6, i3⟩ : ∃ t, writeAccountInfo (b + 88 + 112) holder s5 = .ok () t := ⟨_, rfl⟩
  obtain ⟨u, hd⟩ : ∃ t, writeInstruction b (token + 8) (b + 40) 3 (b + 256) 9 s6 = .ok () t := ⟨_, rfl⟩
  have oh : OnlyMem s6 u := by cases hd; rfl
  obtain ⟨o1, x1⟩ := meta_ m1 (by omega)
  obtain ⟨o2, x2⟩ := meta_ m2 (by omega)
  obtain ⟨o3, x3⟩ := meta_ m3 (by omega)
  obtain ⟨o4, y1⟩ := info_ i1 (by omega)
  obtain ⟨o5, y2⟩ := info_ i2 (by omega)
  obtain ⟨o6, y3⟩ := info_ i3 (by omega)
  have r := (((((((od.trans o1).trans o2).trans o3).trans o4).trans o5).trans o6).trans oh).rest
  obtain ⟨laid, t6⟩ := CurveHandlers.burn_laid (by omega) m1 m2 m3 i1 i2 i3
  obtain ⟨head, wh⟩ := head_ok hd (by omega)
  have up0 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : d.mem x = s.mem x := (wd.mem x (by omega)).trans (us.mem x l)
  have up3 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s3.mem x = s.mem x :=
    (x3.mem x (by omega)).trans ((x2.mem x (by omega)).trans ((x1.mem x (by omega)).trans (up0 x l)))
  have up4 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s4.mem x = s.mem x := (y1.mem x (by omega)).trans (up3 x l)
  have up5 (x : UInt64) (l : s.stackSp.toNat ≤ x.toNat) : s5.mem x = s.mem x := (y2.mem x (by omega)).trans (up4 x l)
  have far (x : UInt64) (l : x.toNat < b.toNat ∨ s.stackSp.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    (wh.mem x (by omega)).trans ((t6.mem x (by omega)).trans ((wd.mem x (by omega)).trans (congrFun r0.1 x)))
  have code : u.readU8 (b + 256) = 8 ∧ u.readU64 (b + 256 + 1) = amount := by
    have z (x : UInt64) (l : b.toNat + 256 ≤ x.toNat) : u.mem x = d.mem x := (wh.mem x (by omega)).trans (t6.mem x (by omega))
    exact ⟨(z _ (by omega)).trans dat.1, (read64_same (by omega) fun x l _ => z x (by omega)).trans dat.2⟩
  have frame : CpiScratchFrame b s.stackSp s u := {
    sp := r.sp.trans sp
    handler := r.handler.trans r0.2.handler
    caller := r.caller.trans r0.2.caller
    txAlloc := r.txAlloc.trans r0.2.txAlloc
    slot := r.slot.trans r0.2.slot
    trace := r.trace.trans r0.2.trace
    privileges := r.privileges.trans r0.2.privileges
    origDataLens := r.lens.trans r0.2.lens
    sysvars := r.sysvars.trans r0.2.sysvars
    outside := far }
  have q2 : b + 88 + 56 + 56 = b + 88 + 112 := by rw [UInt64.add_assoc (b + 88)]; rfl
  have q1 : b + 40 + 16 + 16 = b + 40 + 32 := by rw [UInt64.add_assoc (b + 40)]; rfl
  have infos := burn_infos (token := token) (amount := amount) (by omega) a1 a2 a4 i1 i2 i3 (fun x l => up3 x (by omega)) fun x l => wh.mem x (by omega)
  obtain ⟨e1, e2, e3⟩ := burn_entries (u := u) (by omega) m1 m2 m3 fun x l =>
    (wh.mem x (by omega)).trans ((y3.mem x (by omega)).trans ((y2.mem x (by omega)).trans (y1.mem x (by omega))))
  have metas : MetasReady u (b + 40) (rows ⟨token, source, mint, holder, amount⟩) := by
    refine ⟨by simp [rows]; omega, ?_⟩
    simp only [rows, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, decodeCpiMetas, expectedCpiMetasList, q1, e1.1, e1.2.1, e1.2.2, e2.1,
      e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2]
    rfl
  have hdr : IxHdrReady u b (AccountView.keyPtr token) (b + 40) 3 (b + 256) 9 := ⟨by omega, head⟩
  have wire : CpiInvokeSpec s u ⟨b, b + 88, 3, 0, 0⟩ token ⟨b + 256, 9⟩ (rows ⟨token, source, mint, holder, amount⟩) (burnt ⟨token, source, mint, holder, amount⟩) :=
    CpiInvokeSpec.of_slices (L := ⟨b, b + 40, b + 88, rows ⟨token, source, mint, holder, amount⟩, burnt ⟨token, source, mint, holder, amount⟩, 0, 0⟩)
      (program := token) (ix := ⟨b + 256, 9⟩) frame metas infos hdr
  have ne {x : UInt64} (l : 0 < x.toNat) : x ≠ 0 := fun q => by rw [q] at l; exact absurd l (by decide)
  have window {a : UInt64} (l : Account a) : AccWindow a := by have := l.1; have := l.2; exact ⟨by omega, by omega⟩
  obtain ⟨admitted, kept, moved⟩ := burns (call := ⟨b, b + 88, 3, 0, 0⟩) can three answers wire low ⟨code.1, code.2⟩ rfl
    (fun z => ne (by omega : 0 < (b + 40).toNat) (head.2.1.symm.trans z)) reach.writes reach.signed reach.allocated
    (r.linked.trans (r0.2.linked.trans reach.linked))
  obtain ⟨t, go, spec⟩ := CpiMarshalForward.of_slices_forward (err := id) (reserve := 272) (L := ⟨b, b + 40, b + 88, rows ⟨token, source, mint, holder, amount⟩,
    burnt ⟨token, source, mint, holder, amount⟩, 0, 0⟩) (program := token) (ix := ⟨b + 256, 9⟩)
    { ixBounds := by dsimp only; omega
      metasBounds := by simp only [rows, List.length_cons, List.length_nil]; omega
      infosBounds := by simp only [burnt, List.length_cons, List.length_nil]; omega
      stackLimit := low
      disjIxMetas := by simp only [rows, List.length_cons, List.length_nil]; omega
      disjIxInfos := by simp only [burnt, List.length_cons, List.length_nil]; omega
      disjMetasInfos := by simp only [rows, burnt, List.length_cons, List.length_nil]; omega
      metasCount := by simp [rows]
      viewsCount := by simp [burnt] }
    frame metas infos hdr (by omega) (ne (by omega : 0 < b.toNat)) (fun _ => ne (by omega : 0 < (b + 40).toNat)) (fun _ => ne (by omega : 0 < (b + 88).toNat))
    rfl
    (by
      show cpiMetaFlagsValid u.mem (u.readU64 (b + 8)) (u.readU64 (b + 16)).toNat = true
      rw [head.2.1, head.2.2.1, show (3 : UInt64).toNat = 3 from rfl]
      simp only [cpiMetaFlagsValid, q1, e1.2.1, e1.2.2, e2.2.1, e2.2.2, e3.2.1, e3.2.2]
      decide)
    (fun x m => window (three.all _ (by
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> simp [burnt])))
    (fun x m => window (three.all x m)) three.names
    (fun x m => ⟨x.1, by
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp [burnt], rfl, reach.slots x m, by
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl
        · exact fun _ => reach.writes.1
        · exact fun _ => reach.writes.2
        · exact fun z => absurd rfl z, by
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl
        · exact fun z => absurd rfl z
        · exact fun z => absurd rfl z
        · exact fun _ => .inl reach.signed⟩)
    (fun z => by rw [show u.cpiBaselineMem = none from r.baseline.trans (r0.2.baseline.trans reach.baseline)] at z; cases z) admitted reach.callers
  refine ⟨t, ?_, fun y l f => ?_, moved t spec.ok⟩
  · unfold tokenBurn
    refine bind_ok.mpr ⟨b, s0, al, bind_ok.mpr ⟨(), _, store8_ok.mpr rfl, bind_ok.mpr ⟨(), d, store64_ok.mpr (by rw [UInt64.add_zero]; exact ed), ?_⟩⟩⟩
    refine bind_ok.mpr ⟨_, _, m1, bind_ok.mpr ⟨_, _, m2, bind_ok.mpr ⟨_, _, m3, bind_ok.mpr ⟨_, _, i1, bind_ok.mpr ⟨_, _, i2, bind_ok.mpr ⟨_, _, i3, ?_⟩⟩⟩⟩⟩⟩
    exact bind_ok.mpr ⟨_, _, hd, go⟩
  · have k := kept y f
    rw [← frame.handler] at k
    refine (spec.ok.writeback y).trans ?_
    split
    · exact k.trans (far y (.inr l))
    · exact far y (.inr l)

end PerpUpG0004.CurveBurns
