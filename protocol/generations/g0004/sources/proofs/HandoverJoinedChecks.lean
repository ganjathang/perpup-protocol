/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  An accepted run for `graduate_joined`. The Wrapper's `graduate` starts a market from bytes, and its call of the Curve is
  answered by the Curve's own program: the stand-in `answer` takes accounts and data from the call as the Wrapper made it, lets the
  loader of the runtime model lay them out, runs the Curve from its entry point, which reads the first byte, and hands back the six
  accounts that it may write. The `#guard` lines evaluate, for a curve without pot and pool part and for one with both, that all
  parts of the run are accepted (`Cut`), every premise of the theorem, `Ran` included, and its conclusions: tests by evaluation, not
  proofs. With another first byte the Curve refuses the same call. The other called programs, among them the Token program that the
  Curve calls, are simple stand-ins (`acts`, `pays`). The records are chosen for the sums, not written by the programs: the curve's buffer
  is larger than the Curve itself lets it grow.
-/
import PerpUpG0004.HandoverJoined
import PerpUpG0004.LoaderExample
import PerpUpG0004.LpFoundedChecks
import PerpUpG0004.Curve.Program

set_option autoImplicit false

namespace PerpUpG0004.HandoverJoinedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpHistoryChecks PerpUpG0004.LpFoundedChecks
open PerpUpG0004.EntryProofs (toChecked toCall begun paying)
open PerpUpG0004.GraduationMoney (afterHandover)
open PerpUpG0004.HandoverJoined (handoverOp seat)
open PerpUpG0004.Loader (Instr)
open PerpUpG0003.Steps (bind_ok require_ok)
open PerpUpG0004.HandoverMoney (written)
open PerpUpG0004.CurveChecks (Words arr data prog base word putKey putWords account holding tokenProgram quoteMint
  programId mintKey derived register configAddress)
open PerpUpG0004.LpFeeChecks (adding dexKey)
open PerpUpG0004.LpRedeemChecks (vaultKey)

/-! ### The Curve answers the call -/

/-- The Token program as the Curve calls it: TransferChecked (12) moves the amount, SetAuthority (6) names the new
    mint authority. -/
def pays (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × UInt64) :=
  let at' (i : UInt64) := word m (inv.metasPtr + 16 * i) - 8 + 88
  let set (p v : UInt64) := (p, v - word m p)
  let key (i : UInt64) := word m (inv.dataPtr + 3 + 8 * i)
  if m inv.dataPtr == 12 then
    let amount := word m (inv.dataPtr + 1)
    [(at' 0 + tokenAmount, 0 - amount), (at' 2 + tokenAmount, amount)]
  else [set (at' 0) ((1 : UInt64) ||| (key 0 <<< 32)), set (at' 0 + 4) (key 0), set (at' 0 + 12) (key 1), set (at' 0 + 20) (key 2),
    set (at' 0 + 28) (key 3)]

def now : UInt64 := 1700000000

def keyIn (m : UInt64 → UInt8) (p : UInt64) : Pubkey := ⟨word m p, word m (p + 8), word m (p + 16), word m (p + 24)⟩

/-- The places of the accounts of a call in the caller's memory, each with the flags that the call gives it: writable, signer. -/
def places (m : UInt64 → UInt8) (inv : CpiInvocation) : List (UInt64 × Bool × Bool) :=
  (List.range inv.metasLen.toNat).map fun i =>
    let q := inv.metasPtr + 16 * UInt64.ofNat i
    (word m q - 8, m (q + 8) != 0, m (q + 9) != 0)

/-- **The call as an instruction for the called program**: program, flags and data as the call `inv` names them in the memory `m`,
    and the accounts with what they hold in the memory `held`. -/
def served (m held : UInt64 → UInt8) (inv : CpiInvocation) : Instr where
  chain := Loader.Example.chainOf ((places m inv).map fun p => {
    key := keyIn held (p.1 + 8), owner := keyIn held (p.1 + 40), lamports := word held (p.1 + 72)
    data := (bytes ({ mem := held }, p.1)).extract 88 (88 + (word held (p.1 + 80)).toNat) }) 1001 now
  metas := (places m inv).map fun p => ⟨keyIn held (p.1 + 8), p.2.1⟩
  signers := ((places m inv).filter fun p => p.2.2).map fun p => keyIn held (p.1 + 8)
  data := ⟨((List.range inv.dataLen.toNat).map fun i => m (inv.dataPtr + UInt64.ofNat i)).toArray⟩
  program := keyIn m inv.progKeyPtr
  answers := adding pays

/-- `s`, with the accounts, the data and the program's id of the instruction and the top of the stack read once (`calm_is`). -/
def calm (x : Instr) (s : SvmState) : SvmState :=
  ((x.dataAt, 64) :: (x.programAt, 32) :: (0x2fffffe00, 512) :: (List.range x.metas.length).map fun i =>
    (x.slot i, 88 + min (x.account i).data.size 656)).foldl (fun s (p, n) => once s p n) s

theorem calm_is (x : Instr) (s : SvmState) : calm x s = s := by
  have all (l : List (UInt64 × Nat)) : ∀ s : SvmState, l.foldl (fun s (p, n) => once s p n) s = s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons w l ih => exact fun s => (ih _).trans (once_is s w.1 w.2)
  exact all _ s

/-- The runtime around the Curve's program: an accepted run from its entry point hands back owner, length and data of the accounts
    that the call names as writable. -/
def answer (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  let x := served m m inv
  match Curve.entrypoint ACC_MEM_LO (calm x x.state) with
  | .err e _ => (e, m)
  | .ok _ y =>
    let back := ((places m inv).zipIdx.filter fun w => w.1.2.1).map fun w => (w.1.1, bytes (y, x.slot w.2))
    (0, fun a => match back.find? fun (p, b) => p ≤ a && (a - p).toNat < b.size with
      | some (p, b) => let i := (a - p).toNat
        if 40 ≤ i ∧ i < 72 ∨ 80 ≤ i then b[i]! else m a
      | none => m a)

def programs (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if word m inv.progKeyPtr == CURVE_PROGRAM_0 then answer m inv else LpFoundedChecks.programs m inv

/-! ### The accounts: those of LpFoundedChecks.lean, with what the Curve checks -/

/-- The instructions sysvar: two instructions, the first runs, and the second is the Curve's op 31 with the curve as its first
    account. -/
def instructions (curve : Words) : List UInt8 :=
  let key (k : Words) := [k.1, k.2.1, k.2.2.1, k.2.2.2].flatMap CurveChecks.leBytes
  [2, 0, 6, 0, 42, 0] ++ ([0, 0] ++ List.replicate 32 0 ++ [0, 0]) ++
    ([1, 0, 0] ++ key curve ++ key curveProgram ++ [1, 0, 31]) ++ [0, 0]

def ready : SvmState :=
  let s := LpFoundedChecks.given
  let c := base 24 + 88
  let g := base 20 + 88
  let r := base 27 + 88
  let version : UInt64 := 6
  let s := putWords s [(data + 1, version), (c + Curve.Crv.target, 1000000000), (c + Curve.Crv.buffer, 60000000),
    (c + Curve.Crv.bufferPaid, 0), (c + Curve.Crv.reserve, 1000000000), (c + Curve.Crv.capitalPaid, 0),
    (c + Curve.Crv.headVersion, version)]
  let s := putKey (putKey s (c + Curve.Crv.escrow) (named 25)) (c + Curve.Crv.feeEscrow) (named 26)
  let s := account s 20 0 (0, 0, 0, 0) register Curve.configSize
  let s := (s.writeU64 g Curve.configMagic).writeU8 (g + Curve.Cfg.bump) CurveChecks.configBump
  let s := putKey s (base 20 + 8) (derived (configAddress (base 20 + 40)) s)
  let s := putKey (putWords s [(r, Curve.releaseMagic), (r + Curve.Rel.sequence, version)]) (base 27 + 40) register
  let s := (s.writeU16 (r + Curve.Rel.handoverIface) 1).writeU16 (r + Curve.Rel.verifierIface) 1
  let s := s.writeU16 (r + Curve.Rel.timeOffset) 93
  let s := (s.writeU16 (r + Curve.Rel.slotOffset) 208).writeU32 (r + Curve.Rel.evidenceMinSize) 304
  let s := putKey (putKey s (r + Curve.Rel.feedProgram) priceProgram) (r + Curve.Rel.quoteMint) quoteMint
  let s := putKey (putKey s (r + Curve.Rel.vault) vaultKey) (r + Curve.Rel.preState) dexKey
  let s := putWords s [(base 18 + 88 + Price.publishTime, now), (base 9 + 88 + Curve.Mint.supply, 3000000000)]
  let all := instructions (derived (LpAddressChecks.read (base 24 + 8)) s)
  let s := account s 28 0
    (Curve.INSTRUCTIONS_SYSVAR_0, Curve.INSTRUCTIONS_SYSVAR_1, Curve.INSTRUCTIONS_SYSVAR_2, Curve.INSTRUCTIONS_SYSVAR_3)
    (0, 0, 0, 0) (UInt64.ofNat all.length)
  all.zipIdx.foldl (fun s (b, i) => s.writeU8 (base 28 + 88 + UInt64.ofNat i) b) s

/-- The same curve with a pot of 30 and a pool part of 25 units of the quote coin, and a supply of only 40 above the target: the
    capital has room for 40 of the 55, and the market's buffer gets the other 15. -/
def withPot : SvmState :=
  putWords ready [(base 24 + 88 + Curve.Crv.pot, 30000000), (base 24 + 88 + Curve.Crv.poolPart, 25000000),
    (base 26 + 88 + tokenAmount, 115000000), (base 9 + 88 + Curve.Mint.supply, 1040000000)]

/-- The entry of `graduate`. The market, account 12, is the one that the run of `ReserveMarket` in LpFoundedChecks.lean left. -/
def entry (ready : SvmState) : SvmState :=
  lay ((List.range 29).map fun i => if i == 12 then (LpFoundedChecks.after, base 1) else (ready, base (UInt64.ofNat i)))
    { ready with slot := 1001, unixTimestamp := now, cpiHandler := programs }

/-! ### The parts of the run, faster (see `rest`) -/

def toCallQuick (arr ctx : UInt64) : SolanaM UInt64 := do
  quickAccounts ctx
  rest
  let c ← loadU64 ctx Ctx.curve
  callInitAdapter ctx arr
  callRecord arr
  callCrank arr
  rest
  pure c

theorem to_call_quick (arr ctx : UInt64) : toCallQuick arr ctx = toCall arr ctx := by
  unfold toCallQuick toCall quickAccounts createAccounts
  simp only [rest_is, pure_bind]

/-- `s`, with the accounts, the list and the instruction data read once: the same state (`still_is`). -/
def still (s : SvmState) : SvmState := match rest s with | .ok _ t => t | .err _ t => t

theorem still_is (s : SvmState) : still s = s := by rw [still, rest_is]; rfl

/-! ### The Curve's entry point, up to its `handover` -/

/-- The steps of the entry point before `handover`, for the byte `handoverOp`, with the list, the data and the id for it. -/
def beforeHandover (raw : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let (n, a0, ix, program) ← Input.parseIxOnly raw
  SolanaM.require (ix.len >= 1) Curve.errMalformed
  let input ← stackAlloc 40
  let arr ← stackAlloc 128
  storeU64 input 0 n
  storeU64 input 8 a0
  storeU64 input 16 ix.ptr
  storeU64 input 24 ix.len
  storeU64 input 32 program
  let op ← loadU8 ix.ptr 0
  SolanaM.require (op == handoverOp) Curve.errMalformed
  Curve.withAccounts input arr 15 10 Curve.noAlias
  let data ← loadU64 input 16
  let program ← loadU64 input 32
  pure (arr, data, program)

theorem along {α β γ : Type} {m : SolanaM α} {f : α → SolanaM β} {g : α → SolanaM γ} {s : SvmState} {b : β} {c : γ} {e w : SvmState}
    (h : (m >>= f) s = .ok b e) (k : ∀ a t, f a t = .ok b e → g a t = .ok c w) : (m >>= g) s = .ok c w := by
  obtain ⟨a, t, h1, h2⟩ := bind_ok.mp h
  exact bind_ok.mpr ⟨a, t, h1, k a t h2⟩

/-- **These steps and an accepted `handover` are an accepted run of the Curve's entry point.** -/
theorem beforeHandover_runs {raw list ix id : UInt64} {s x y : SvmState} (h : beforeHandover raw s = .ok (list, ix, id) x)
    (run : Curve.handover list ix id x = .ok () y) : Curve.entrypoint raw s = .ok () y := by
  unfold beforeHandover at h
  unfold Curve.entrypoint
  refine along h ?_
  rintro ⟨n, a0, i, p⟩ _ h
  refine along h fun _ _ h => along h fun input _ h => along h fun arr _ h => along h fun _ _ h => along h fun _ _ h =>
    along h fun _ _ h => along h fun _ _ h => along h fun _ _ h => along h fun op t h => ?_
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨c, e⟩ := require_ok.mp h1
  rw [e] at h
  rw [show op = handoverOp from eq_of_beq c]
  show Curve.runHandover input arr t = _
  unfold Curve.runHandover
  refine along h fun _ _ h => along h fun _ _ h => along h fun _ _ h => ?_
  cases h
  exact run

/-! ### The premises and the statement, evaluated -/

/-- The four words of a key at `p`. -/
def fourth (s : SvmState) (p : UInt64) : Words := (s.readU64 p, s.readU64 (p + 8), s.readU64 (p + 16), s.readU64 (p + 24))

/-- `Shown`. -/
def shown (x : UInt64) (s : SvmState) (y : UInt64) (t : SvmState) : Bool :=
  let size := s.readU64 (x + 80)
  fourth t (y + 8) == fourth s (x + 8) && fourth t (y + 40) == fourth s (x + 40) && t.readU64 (y + 80) == size &&
    (List.range size.toNat).all fun i => t.mem (y + 88 + UInt64.ofNat i) == s.mem (x + 88 + UInt64.ofNat i)

/-- The first `n` accounts of the list are laid out in ascending order with room behind each, below them the list and the stack,
    and their lengths are recorded: what `Input`, the distinct entries, `Spaced` and `Recorded` ask. -/
def ordered (s : SvmState) (arr : UInt64) (n : Nat) (stack : Nat) : Bool :=
  let at' (i : Nat) := s.readU64 (arr + 8 * UInt64.ofNat i)
  stack ≤ s.stackSp.toNat && s.stackSp.toNat < ACC_MEM_LO.toNat && s.stackSp ≤ arr && arr.toNat + 8 * n ≤ ACC_MEM_LO.toNat &&
    (List.range n).all fun i => ACC_MEM_LO ≤ at' i && (at' i).toNat < 2 ^ 62 &&
      s.callerSlotOrigDataLens (at' i) == some (s.readU64 (at' i + 80)) &&
      (i + 1 == n || (at' i).toNat + 88 + (s.readU64 (at' i + 80)).toNat + 10240 ≤ (at' (i + 1)).toNat)

/-- `Parties`. -/
def parties (s : SvmState) : Bool :=
  let at' (i : UInt64) := s.readU64 (arr + 8 * i)
  let key (i : UInt64) := fourth s (at' i + 8)
  paying.all (key 11 != key ·) && [(8 : UInt64), 9, 19, 25, 26].all (key 24 != key ·) && begun.all (key 9 != key ·) &&
    [(25 : UInt64), 26].all (fun j => Curve.tokenSize ≤ s.readU64 (at' j + 80)) && Curve.mintSize ≤ s.readU64 (at' 9 + 80)

/-- `Ran` for the call between `n` and `a`. The Curve's program, run once more from the loader's state of the call that the Wrapper
    made, with the accounts as they stand in `n`, comes to its `handover` in `x` (`beforeHandover_runs`) and ends in `y`. -/
def ran (n a : SvmState) : Bool :=
  match a.cpiTrace.getLast? with
  | none => false
  | some inv =>
  let call := served a.mem n.mem inv
  match beforeHandover ACC_MEM_LO (calm call call.state) with
  | .err _ _ => false
  | .ok (list, ix, id) x =>
  let x := calm call x
  match Curve.handover list ix id x with
  | .err _ _ => false
  | .ok _ y =>
    let y := calm call y
    let place (j : UInt64) := n.readU64 (arr + 8 * seat j)
    let at' (j : UInt64) := x.readU64 (list + 8 * j)
    fourth x id == fourth n (n.readU64 (arr + 8 * 23) + 8) &&
      (x.readU8 ix == handoverOp && x.readU64 (ix + 1) == n.readU64 (data + 1) && x.readU8 (ix + 9) == n.readU8 (data + Bump.pool)) &&
      (List.range 15).all (fun j => shown (place (UInt64.ofNat j)) n (at' (UInt64.ofNat j)) x) &&
      (0 :: written).all (fun j => shown (at' j) y (place j) a) && ordered x list 15 101000 &&
      written.all fun j => y.readU64 (at' j + 80) == x.readU64 (at' j + 80)

/-- The Curve refuses the same call if its data begin with another byte. -/
def refuses (n a : SvmState) (other : UInt8) : Bool :=
  match a.cpiTrace.getLast? with
  | none => false
  | some inv =>
  let call := served a.mem n.mem inv
  let call := { call with data := call.data.set! 0 other }
  match Curve.entrypoint ACC_MEM_LO (calm call call.state) with
  | .err _ _ => true
  | .ok _ _ => false

/-- What `graduate_joined` says, for a curve with a reserve of 1,000 units of the quote coin whose buffer, pot and pool part are
    together `fees`, of which `more` joins the capital. -/
def told (fees more : Nat) (s a t : SvmState) : Bool :=
  let at' (i : UInt64) := s.readU64 (arr + 8 * i) + 88
  let nat (o : UInt64) := (s.readU64 (at' 24 + o)).toNat
  let was (i o : UInt64) := s.readU64 (at' i + o)
  let is (z : SvmState) (i o : UInt64) := z.readU64 (at' i + o)
  let reserve := nat Curve.Crv.reserve
  let kept := nat Curve.Crv.buffer + (nat Curve.Crv.pot + nat Curve.Crv.poolPart)
  let shares := (was 9 Curve.Mint.supply).toNat
  let extra := min (nat Curve.Crv.pot + nat Curve.Crv.poolPart) (shares - nat Curve.Crv.target)
  reserve == 1000000000 && kept == fees && extra == more && nat Curve.Crv.target ≤ shares &&
    (is t 25 tokenAmount).toNat + reserve == (was 25 tokenAmount).toNat &&
    (is t 26 tokenAmount).toNat + kept == (was 26 tokenAmount).toNat &&
    is t 9 Curve.Mint.supply == was 9 Curve.Mint.supply &&
    s.readU64 (at' 8 - 8) == 0 && s.readU64 (at' 19 - 8) == 0 &&
    (is a 8 tokenAmount).toNat == reserve + extra && (is a 19 tokenAmount).toNat + extra == kept && is t 19 tokenAmount == 0 &&
    is t 11 tokenAmount == was 11 tokenAmount + (is a 8 tokenAmount + is a 19 tokenAmount) &&
    (is t 15 Pfl.capital).toNat == reserve + extra && is t 12 Mkt.buffer == is a 12 Mkt.buffer + is a 19 tokenAmount

/-- An accepted run through all parts of `Cut`, with the premises and the statement. -/
def joins (fees more : Nat) (s : SvmState) : Bool :=
  match toChecked arr data prog s with
  | .err _ _ => false
  | .ok (ctx, values, clock, _) m =>
  match toCallQuick arr ctx (still m) with
  | .err _ _ => false
  | .ok c n =>
  let n := still n
  match callHandover ctx arr n with
  | .err _ _ => false
  | .ok _ a =>
  let a := still a
  match afterHandover arr ctx values clock c a with
  | .err _ _ => false
  | .ok _ t => ordered s arr 29 120000 && parties s && ran n a && refuses n a (handoverOp - 1) && told fees more s a (still t)

#guard joins 60000000 0 (still (entry ready))
#guard joins 115000000 40000000 (still (entry withPot))

end PerpUpG0004.HandoverJoinedChecks
