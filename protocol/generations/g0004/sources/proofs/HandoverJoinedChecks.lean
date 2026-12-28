/-
  SPDX-License-Identifier: Apache-2.0
  SPDX-FileCopyrightText: 2026 The PerpUp Authors

  An accepted run for `graduate_joined`. The Wrapper's `graduate` starts a market from bytes, and its call of the Curve is
  answered by the Curve's own `handover`: the stand-in `answer` lays the fifteen accounts of the call out as the loader would,
  runs the Lean function on them and hands back the six accounts that it may write. The `#guard` lines evaluate, for a curve
  without pot and pool part and for one with both, that all parts of the run are accepted (`Cut`), every premise of the theorem, `Ran` included, and its conclusions: tests by evaluation, not
  proofs. The other called programs, among them the Token program that the Curve calls, are simple stand-ins (`acts`, `pays`).
-/
import PerpUpG0004.HandoverJoined
import PerpUpG0004.LpFoundedChecks

set_option autoImplicit false

namespace PerpUpG0004.HandoverJoinedChecks

open LeanSVM LeanSVM.CPI LeanSVM.Verify PerpUpG0004.Wrapper PerpUpG0004.LpHistoryChecks PerpUpG0004.LpFoundedChecks
open PerpUpG0004.EntryProofs (toChecked toCall begun paying)
open PerpUpG0004.GraduationMoney (afterHandover)
open PerpUpG0004.HandoverJoined (seat)
open PerpUpG0004.HandoverMoney (written)
open PerpUpG0004.CurveChecks (Words arr data prog base word putKey putWords account holding tokenProgram quoteMint
  programId mintKey derived register configAddress)
open PerpUpG0004.LpFeeChecks (adding dexKey)
open PerpUpG0004.LpCohortChecks (vaultKey)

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

def curveId : List UInt8 := [curveProgram.1, curveProgram.2.1, curveProgram.2.2.1, curveProgram.2.2.2].flatMap CurveChecks.leBytes

def now : UInt64 := 1700000000

/-- The state in which the Curve begins: its accounts are those at the places `from_` of the memory `m`, each with the signer flag
    beside it, and its instruction data is `sent`. -/
def entering (m : UInt64 → UInt8) (from_ : List (UInt64 × UInt8)) (sent : List UInt8) : SvmState :=
  let low : SvmState := { mem := fun a => if data ≤ a then sent.getD (a - data).toNat 0 else 0, 
                          cpiHandler := adding pays, slot := 1001, unixTimestamp := now }
  let s := { lay (from_.map fun p => ({ mem := m }, p.1)) (putKey low prog curveProgram) with callerProgramId := curveId }
  (from_.zipIdx.foldl (fun s (p, i) => s.writeU8 (base (UInt64.ofNat i) + 1) p.2) s)

/-- The runtime around the Curve's own `handover`: an accepted run hands back owner, length and data of the accounts that the call
    names as writable. -/
def answer (m : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  let metas := (List.range inv.metasLen.toNat).map fun i => inv.metasPtr + 16 * UInt64.ofNat i
  let places := metas.map fun q => (word m q - 8, m (q + 9))
  match Curve.handover arr data prog (entering m places ((List.range 10).map fun i => m (inv.dataPtr + UInt64.ofNat i))) with
  | .err e _ => (e, m)
  | .ok _ y =>
    let back := ((metas.zip places).zipIdx.filter fun w => m (w.1.1 + 8) != 0).map fun w =>
      (w.1.2.1, bytes (y, base (UInt64.ofNat w.2)))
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

def feedProgram : Words := (FEED_PROGRAM_0, FEED_PROGRAM_1, FEED_PROGRAM_2, FEED_PROGRAM_3)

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
  let s := putKey (putKey s (r + Curve.Rel.feedProgram) feedProgram) (r + Curve.Rel.quoteMint) quoteMint
  let s := putKey (putKey s (r + Curve.Rel.vault) vaultKey) (r + Curve.Rel.preState) dexKey
  let s := putWords s [(base 18 + 88 + Price.publishTime, now), (base 9 + 88 + Curve.Mint.supply, 3000000000)]
  let all := instructions (derived (LpCollectChecks.read (base 24 + 8)) s)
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
  lay ((List.range 30).map fun i => if i == 12 then (LpFoundedChecks.after, base 1) else (ready, base (UInt64.ofNat i)))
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
def ordered (s : SvmState) (n : Nat) (stack : Nat) : Bool :=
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

/-- `Ran` for the call between `n` and `a`: the Curve's function, run once more from what stands in `n`, ends in `y`. -/
def ran (n a : SvmState) : Bool :=
  let place (j : UInt64) := n.readU64 (arr + 8 * seat j)
  let ten := 30 :: ((List.range 8).map fun i => n.mem (data + 1 + UInt64.ofNat i)) ++ [n.readU8 (data + Bump.pool)]
  let x := still (entering n.mem ((List.range 15).map fun j => (place (UInt64.ofNat j), if j == 3 then 1 else 0)) ten)
  match Curve.handover arr data prog x with
  | .err _ _ => false
  | .ok _ y =>
    let y := still y
    let at' (j : UInt64) := x.readU64 (arr + 8 * j)
    fourth x prog == fourth n (n.readU64 (arr + 8 * 23) + 8) &&
      (x.readU8 data == 30 && x.readU64 (data + 1) == n.readU64 (data + 1) && x.readU8 (data + 9) == n.readU8 (data + Bump.pool)) &&
      (List.range 15).all (fun j => shown (place (UInt64.ofNat j)) n (at' (UInt64.ofNat j)) x) &&
      (0 :: written).all (fun j => shown (at' j) y (place j) a) && ordered x 15 101000 &&
      written.all fun j => y.readU64 (at' j + 80) == x.readU64 (at' j + 80)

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
  | .ok _ t => ordered s 30 120000 && parties s && ran n a && told fees more s a (still t)

#guard joins 60000000 0 (still (entry ready))
#guard joins 115000000 40000000 (still (entry withPot))

end PerpUpG0004.HandoverJoinedChecks
