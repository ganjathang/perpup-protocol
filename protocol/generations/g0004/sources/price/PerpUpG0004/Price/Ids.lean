-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.DslPubkeyQuery

/-!
# The keys compiled into the price program

These are Mainnet's, so that the program reads real pool and Pyth accounts in the simulator. A build for another
cluster changes this file: Raydium's program and the quote mint differ there. No identity of this program is frozen.
-/
set_option autoImplicit false

namespace PerpUpG0004.Price.Ids

open LeanSVM.Verify

/-- Raydium AMM v4, `675kPX9MHTjS2zt1qfr1NYHuzeLXfQM9H24wFSUt1Mp8`. -/
def RAYDIUM : Pubkey := ⟨0x3fc30236c449d94b, 0x4c52a316ed907720, 0xa9a221f15c97b9a1, 0xcd8ab6f87decff0c⟩
/-- SPL Token, `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`. -/
def TOKEN : Pubkey := ⟨0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a⟩
/-- USDC, `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v`. -/
def USDC : Pubkey := ⟨0x3aaddbbef37afac6, 0x3174c9ab6af3653d, 0xe4e0f6d2c2e4bbb1, 0x615d2f450302a67c⟩
/-- wSOL, `So11111111111111111111111111111111111111112`. -/
def WSOL : Pubkey := ⟨0x8481abfe57889b06, 0x35c01846637f68fb, 0x553beb1adc39c4da, 0x0100000000f0a098⟩
/-- The Pyth receiver that owns the push accounts, `rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ`. -/
def PYTH_RECEIVER : Pubkey := ⟨0x48a6f752bbfab70c, 0x908b019a7d315bbb, 0x01fefa744702cb57, 0x815838cc98dfc4e6⟩

end PerpUpG0004.Price.Ids
