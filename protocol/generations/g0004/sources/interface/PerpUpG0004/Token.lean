-- SPDX-License-Identifier: Apache-2.0
-- SPDX-FileCopyrightText: 2026 The PerpUp Authors
import LeanSVM.Verify.TokenWords

/-!
Every read of a token account and a mint of SPL Token. Upstream reads these fields by number inside its accessors, so
each number here is proved to be the one the accessor reads.
-/
set_option autoImplicit false

namespace PerpUpG0004.Token
open LeanSVM LeanSVM.Verify

export LeanSVM.Verify (splTokenProgId)

def accountSize : Nat := 165
def mintOff : Nat := 0
def ownerOff : Nat := 32
def amountOff : Nat := 64
def delegateTagOff : Nat := 72
def delegateOff : Nat := 76
def stateOff : Nat := 108
def nativeTagOff : Nat := 109
def nativeReserveOff : Nat := 113
def delegatedAmountOff : Nat := 121
def closeAuthorityTagOff : Nat := 129
def closeAuthorityOff : Nat := 133

def mintSize : Nat := 82
def mintSupplyOff : Nat := 36
def mintDecimalsOff : Nat := 44
def mintInitializedOff : Nat := 45
def mintFreezeTagOff : Nat := 46

variable (a : ChainAcct)

theorem mint_read : a.splMint = byteArrayReadPubkey a.data mintOff := rfl
theorem owner_read : a.splOwner = byteArrayReadPubkey a.data ownerOff := rfl
theorem amount_read : a.splAmount = byteArrayReadU64 a.data amountOff := rfl
theorem delegateTag_read : a.splDelegateOpt = byteArrayReadU32 a.data delegateTagOff := rfl
theorem delegate_read : a.splDelegate = byteArrayReadPubkey a.data delegateOff := rfl
theorem state_read : a.splState = byteArrayRead a.data stateOff := rfl
theorem nativeTag_read : a.splIsNative = byteArrayReadU32 a.data nativeTagOff := rfl
theorem nativeReserve_read : a.splNativeReserve = byteArrayReadU64 a.data nativeReserveOff := rfl
theorem delegatedAmount_read : a.splDelegatedAmount = byteArrayReadU64 a.data delegatedAmountOff := rfl
theorem closeAuthorityTag_read : a.splCloseAuthOpt = byteArrayReadU32 a.data closeAuthorityTagOff := rfl
theorem closeAuthority_read : a.splCloseAuth = byteArrayReadPubkey a.data closeAuthorityOff := rfl
theorem mintSupply_read : a.splSupply = byteArrayReadU64 a.data mintSupplyOff := rfl

theorem account_size (c : Chain) (mint key : Pubkey) :
    IsTokenAccount c mint key ↔ (c.acctOrEmpty key).owner = splTokenProgId ∧
      (c.acctOrEmpty key).data.size = accountSize ∧ (c.acctOrEmpty key).splMint = mint := Iff.rfl

theorem mint_fields (mint : ChainAcct) :
    NobodyCanFreeze mint ↔ mint.owner = splTokenProgId ∧ mint.data.size = mintSize ∧
      byteArrayRead mint.data mintInitializedOff = 1 ∧ byteArrayReadU32 mint.data mintFreezeTagOff = 0 := Iff.rfl

end PerpUpG0004.Token
