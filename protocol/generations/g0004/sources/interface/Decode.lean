-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import Lean.Data.Json
import PerpUpG0004.EmitTables
import Percolator.Oracle.Records
import Percolator.Records

/-!
Reads the accounts that the harness recorded, in the file named by `PERPUP_ACCOUNTS`, with upstream's own decoders.
What it writes is what the client and the harness must read from the same bytes. Each decoder also reads two patterns:
no two places read alike in both, so that a field read at a wrong place shows.
-/
set_option autoImplicit false

open Lean PerpUpG0004.Emit

private def decoders : List (String × (ByteArray → Json)) :=
  [("dex", decode% Percolator.Rec.Dex), ("market", decode% Percolator.Rec.Market),
   ("portfolio", decode% Percolator.Rec.Portfolio), ("leg", decode% Percolator.Rec.Leg),
   ("adapter", decode% Percolator.Oracle.Rec.Adapter)]

/-- The patterns: byte `i` is the low and the high byte of `i`. The client and the harness build the same. -/
private def patterns : List (String × ByteArray) :=
  let of (byte : Nat → Nat) : ByteArray := ⟨((List.range 1024).map fun i => UInt8.ofNat (byte i)).toArray⟩
  [("low", of fun i => i % 256), ("high", of fun i => i / 256 + 1)]

private def unhex (text : String) : ByteArray :=
  let digit (c : Char) := "0123456789abcdef".toList.idxOf c
  let rec pairs : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (digit a * 16 + digit b) :: pairs rest
    | _ => []
  ⟨(pairs text.toList).toArray⟩

private def decodeAll : IO Unit := do
  let some path ← IO.getEnv "PERPUP_ACCOUNTS" | throw (IO.userError "PERPUP_ACCOUNTS names no file")
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let accounts ← IO.ofExcept ((← IO.ofExcept (file.getObjVal? "accounts")).getObj?)
  let mut decoded : List (String × Json) := []
  for ⟨name, account⟩ in accounts.toList do
    let record ← IO.ofExcept (account.getObjValAs? String "record")
    let some decode := decoders.lookup record | continue
    let data ← IO.ofExcept (account.getObjValAs? String "data")
    let start ← IO.ofExcept (account.getObjValAs? Nat "at")
    let bytes := unhex data
    decoded := (name, decode (bytes.extract start bytes.size)) :: decoded
  let patterned := patterns.flatMap fun (kind, bytes) =>
    decoders.map fun (record, decode) => (s!"{kind}.{record}", decode bytes)
  IO.println (Json.mkObj (decoded.reverse ++ patterned)).pretty

#eval decodeAll
