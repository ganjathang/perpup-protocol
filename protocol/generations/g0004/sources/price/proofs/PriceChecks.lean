-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.WitnessAuto
import PerpUpG0004.PriceHistory

/-!
# Calls that the program accepts

The statements about accepted calls say nothing if there are none. Here the program itself runs, from serialized
accounts, for all six instructions: each price account starts as 304 zero bytes, is opened, and is refreshed until it
publishes. The `#guard` lines are tests by evaluation, not proofs. That the condition on a state can be met is proved
(`sound_met`).
-/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)

namespace PerpUpG0004.PriceChecks
open PerpUpG0004.Price PerpUpG0004.PriceStep PerpUpG0004.PriceHistory

def key (i : UInt64) : Pubkey := ⟨i, 1, 2, 3⟩
def program : Pubkey := key 99
def price : Pubkey := key 1

def keyAt (off : Nat) (k : Pubkey) : List (Nat × UInt64) :=
  [(off, k.w0), (off + 8, k.w1), (off + 16, k.w2), (off + 24, k.w3)]

def account (k owner : Pubkey) (size : Nat) (words : List (Nat × UInt64)) : ChainAcct :=
  { key := k, owner := owner, lamports := 1000000000,
    data := applyWordsBytes ⟨Array.replicate size 0⟩ (words.map fun w => (UInt64.ofNat w.1, w.2)) }

def vault (k mint : Pubkey) (amount : UInt64) : ChainAcct :=
  account k Ids.TOKEN 165 (keyAt 0 mint ++ [(64, amount), (108, 1)])

def mint (k : Pubkey) (supply decimals : UInt64) : ChainAcct :=
  account k Ids.TOKEN 82 [(36, supply), (44, decimals ||| 0x100)]

/-- A pool at the keys `i` to `i + 3` with the net reserves `coin` and `pc`. It owes 7 of each to Raydium, and a quarter
of its LP count is burned. -/
def poolAt (at_ : Pubkey) (i : UInt64) (coinMint pcMint : Pubkey) (coinDec pcDec coin pc : UInt64) : List ChainAcct :=
  [account at_ Ids.RAYDIUM 752 ([(0, 6), (32, coinDec), (40, pcDec), (192, 7), (200, 7), (720, 4000)] ++
      keyAt 336 (key (i + 1)) ++ keyAt 368 (key (i + 2)) ++ keyAt 400 coinMint ++ keyAt 432 pcMint ++
      keyAt 464 (key (i + 3))),
    vault (key (i + 1)) coinMint (coin + 7), vault (key (i + 2)) pcMint (pc + 7), mint (key (i + 3)) 3000 9]

def pool (i : UInt64) := poolAt (key i) i

def push (posted time value : UInt64) : ChainAcct :=
  account Ids.SOL_ACCOUNT Ids.PYTH_RECEIVER 134 ([(0, priceDiscriminator), (40, 1)] ++ keyAt 41 Ids.SOL_FEED ++
    [(73, value), (81, 1234567), (89, 0xfffffff8), (93, time), (125, posted)])

/-- One call at `slot` and `time` with these accounts beside the price account, whose data is `data`: the data after it,
or nothing if the program refuses. -/
def call (slot time : UInt64) (others : List ChainAcct) (instruction : List UInt8) (data : ByteArray) :
    Option ByteArray :=
  let c := WitnessAuto.mkChain slot ({ account price program 0 [] with data := data } :: others)
    (unixTimestamp := time)
  let metas : List TxAccMeta := ⟨price, true⟩ :: others.map fun a => ⟨a.key, false⟩
  match entry ACC_MEM_LO (serializeTxWithCpi c metas [price] ⟨instruction.toArray⟩ program defaultCpiHandler) with
  | .ok () post => some ((commitIx c metas [price] post).acctOrEmpty price).data
  | .err _ _ => none

def new : ByteArray := ⟨Array.replicate 304 0⟩

/-- An account for the shared place, which no venue read today uses. -/
def spare : ChainAcct := account (key 90) systemProgId 0 []

def bytes (w : UInt64) : List UInt8 := (List.range 8).map fun i => (w >>> UInt64.ofNat (8 * i)).toUInt8

/-- Rests of 2 slots and 1 second, 150 slots until a run ends, a cap of 50 basis points; 2 samples to publish and 3 to
seed, a confidence from 5 to 500 basis points. -/
def parameters : List UInt8 := bytes 0x0032009600010002 ++ bytes 0x01F4000500030002

def head (op : UInt8) : List UInt8 := [op, 0, 0, 0, 0, 0, 0, 0]

def seen (data : Option ByteArray) : Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  data.map fun a =>
    let s := stateOf a
    (runIn s, seededIn s, s.mark, s.pending, s.price, s.conf, s.gap)

/-! ### One pool: 1,000 tokens with 9 decimals against 2,000 USDC -/

def base : Pubkey := key 50
def direct (pc : UInt64) : List ChainAcct := pool 10 base Ids.USDC 9 6 1000000000000 pc

def opened : Option ByteArray := call 100 1000 (direct 2000000000 ++ [spare, mint base 5 9]) (head 0 ++ parameters) new
def look (slot time pc : UInt64) (data : Option ByteArray) : Option ByteArray :=
  data.bind (call slot time (direct pc ++ [spare]) [2])

def second := look 104 1002 2000000000 (look 102 1001 2000000000 opened)
def third := look 106 1003 2000000000 second
def higher := look 110 1005 2200000000 (look 108 1004 2200000000 third)

-- Run, seeding, `M`, pending value, price, confidence, gap.
#guard seen opened == some (0, 0, 2000000, 2000000, 0, 0, 0)
-- Two samples reach `nMin` but not the seeding: nothing is published.
#guard seen second == some (2, 0, 2000000, 2000000, 0, 0, 0)
-- The third seeds and publishes, with the floor as confidence.
#guard seen third == some (3, 1, 2000000, 2000000, 2000000, 1000, 0)
-- 10 % higher at two looks: the cap cuts the second sample. The confidence is at its cap, the gap is not capped.
#guard seen higher == some (5, 1, 2010000, 2200000, 2010000, 100500, 190000)
-- One slot after the pending look: a further value does not replace the nearer one.
#guard seen (look 107 1004 2200000000 third) == some (3, 1, 2000000, 2000000, 2000000, 1000, 0)
-- After a silence the run starts again, and `M` and the price stay.
#guard seen (look 400 1100 2200000000 third) == some (0, 1, 2000000, 2200000, 2000000, 1000, 200000)
-- Another pool is refused, and so is a price account that was opened before.
#guard (third.bind (call 110 1005 (pool 30 base Ids.USDC 9 6 1000000000000 2000000000 ++ [spare]) [2])).isNone
#guard (third.bind (call 110 1005 (direct 2000000000 ++ [spare, mint base 5 9]) (head 0 ++ parameters))).isNone

/-- The state after the third look is sound at its slot. -/
theorem sound_met : Sound 106 ⟨0x0000000301090000, 2000000, 2000000, 106, 1003, 0x0032009600010002, 0x01F4000500030002, 0,
    2000000, 1000, 1003, 106, 106, 106, 0, 6, 0, 0⟩ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#guard (third.map fun a => ((stateOf a).state, (stateOf a).pendingTime, (stateOf a).publishTime, (stateOf a).postedSlot)) ==
  some (0x0000000301090000, 1003, 1003, 106)

/-! ### A CPMM pool: the same reserves, with 2 of each held for the protocol, 2 for the fund and 3 for the creator -/

def cpmmPool (pc : UInt64) : List ChainAcct :=
  [account (key 40) Ids.RAYDIUM_CPMM 637 ([(0, Cpmm.discriminator), (330, 0x060909), (333, 4000), (341, 2), (349, 2),
      (357, 2), (365, 2), (397, 3), (405, 3)] ++ keyAt 72 (key 41) ++ keyAt 104 (key 42) ++ keyAt 136 (key 43) ++
      keyAt 168 base ++ keyAt 200 Ids.USDC ++ keyAt 232 Ids.TOKEN ++ keyAt 264 Ids.TOKEN),
    vault (key 41) base 1000000000007, vault (key 42) Ids.USDC (pc + 7), mint (key 43) 3000 9]

def openedCpmm : Option ByteArray :=
  call 100 1000 (cpmmPool 2000000000 ++ [spare, mint base 5 9]) ([0, 0, 1, 0, 0, 0, 0, 0] ++ parameters) new
def lookCpmm (slot time : UInt64) (data : Option ByteArray) : Option ByteArray :=
  data.bind (call slot time (cpmmPool 2000000000 ++ [spare]) [2])

def thirdCpmm := lookCpmm 106 1003 (lookCpmm 104 1002 (lookCpmm 102 1001 openedCpmm))

#guard seen openedCpmm == some (0, 0, 2000000, 2000000, 0, 0, 0)
#guard seen thirdCpmm == some (3, 1, 2000000, 2000000, 2000000, 1000, 0)
-- The venue stands beside the unit.
#guard openedCpmm.map (fun a => byteArrayReadU64 a 232) == some 0x100
-- The AMM v4 pool is not read as this account's source, nor a CPMM pool without its venue.
#guard (openedCpmm.bind (call 102 1001 (direct 2000000000 ++ [spare]) [2])).isNone
#guard (call 100 1000 (cpmmPool 2000000000 ++ [spare, mint base 5 9]) (head 0 ++ parameters) new).isNone

/-! ### Two pools: 1,000 tokens with 6 decimals against 5 wSOL, and wSOL at 100 USDC. The base is the pc side. -/

def far : List ChainAcct := pool 10 Ids.WSOL base 9 6 5000000000 1000000000
def hop : List ChainAcct := poolAt Ids.HOP_RAYDIUM 20 Ids.WSOL Ids.USDC 9 6 1000000000 100000000

def openedHop : Option ByteArray := call 100 1000 (far ++ hop ++ [spare, mint base 5 6]) (head 1 ++ parameters) new
def lookBoth (slot time : UInt64) (data : Option ByteArray) : Option ByteArray :=
  data.bind (call slot time (far ++ hop ++ [spare]) [3])

#guard seen openedHop == some (0, 0, 500000, 500000, 0, 0, 0)
#guard seen (lookBoth 106 1003 (lookBoth 104 1002 (lookBoth 102 1001 openedHop))) ==
  some (3, 1, 500000, 500000, 500000, 250, 0)

/-! ### Pyth: 200.12345678, more or less 0.01234567 -/

def openedPyth : Option ByteArray :=
  call 100 1000 [push 90 995 20012345678]
    (head 4 ++ (keyAt 0 Ids.WSOL).flatMap (fun w => bytes w.2) ++ bytes 60 ++ bytes 100) new
def refreshed : Option ByteArray := openedPyth.bind (call 101 1001 [push 90 995 20012345678] [5])

-- The price is rounded down and the confidence up; publish time and slot are Pyth's.
#guard refreshed.map (fun a => ((stateOf a).price, (stateOf a).conf, (stateOf a).publishTime, (stateOf a).postedSlot)) ==
  some (200123456, 12346, 995, 90)
-- An update older than the one stored is refused.
#guard (refreshed.bind (call 102 1002 [push 89 994 20012345678] [5])).isNone

end PerpUpG0004.PriceChecks
