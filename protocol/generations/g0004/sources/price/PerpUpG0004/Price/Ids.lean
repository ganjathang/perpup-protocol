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

/-- Raydium CPMM, `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`. -/
def RAYDIUM_CPMM : Pubkey := ⟨0x5259294f8b5a2aa9, 0x955bfd93aa502584, 0x930c92eba8e6acb5, 0x73ec200c69432e94⟩
/-- Token-2022, `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`. -/
def TOKEN_2022 : Pubkey := ⟨0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe⟩

/-- Orca Whirlpool, `whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc`. -/
def WHIRLPOOL : Pubkey := ⟨0x5390908e5f68030e, 0x6aa7f5661c1258e4, 0xf8821ca16a70c7ed, 0xa979782b8f2a95aa⟩

/-- PumpSwap, `pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA`, and its `GlobalConfig`,
`ADyA8hdefvWN2dbGGWFotbzWxrAvLW83WG6QCVXvJKqw`. -/
def PUMPSWAP : Pubkey := ⟨0x76c65e82fcde140c, 0x654065bb18082594, 0xb471d556318d29f4, 0x63a8e9180c09f8d4⟩

def PUMPSWAP_CONFIG : Pubkey := ⟨0xaa551ffe44a60b89, 0xd314ecd2d21cf119, 0xf7eeea4b0a6e3b23, 0xd670e1218e85692b⟩

/-- Meteora DLMM, `LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo`. -/
def METEORA_DLMM : Pubkey := ⟨0x26e884bc2fe1e904, 0xce0c64e2e9cc32c9, 0x92b073621c0c5915, 0xbcb020853bba0857⟩

/-- Raydium CLMM, `CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK`. -/
def RAYDIUM_CLMM : Pubkey := ⟨0xb55dcf049ecad5a5, 0xb12ce32fba14b790, 0x22b792c1c13f1359, 0x1e40b09cd307fd57⟩

/-- Meteora DAMM v2, `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG`. -/
def METEORA_DAMM : Pubkey := ⟨0x9c157a6535212d09, 0x8edb706ab6d4872b, 0x20af6af79f385297, 0xed5af9383a06ed6c⟩

/-! ### The wSOL / USDC pools of a hop

The second pool of `InitHop` is one of these three, by address. A build for another cluster names that cluster's pools
here, as it names its programs and USDC above. -/

/-- Raydium AMM v4, `58oQChx4yWmvKdwLLZzBi4ChoCc2fqCUWBkwMihLYQo2`. -/
def HOP_RAYDIUM : Pubkey := ⟨0xa66ea4672e476e3d, 0xe235fd9dab0bbdb4, 0xeac2596d1d2fc7b4, 0xf122ad7325945cb9⟩
/-- Orca Whirlpool, `Czfq3xZZDmsdGdUyrNLtRhGc47cXcZtLG4crryfu44zE`. -/
def HOP_WHIRLPOOL : Pubkey := ⟨0x1d8d75d0d79036b2, 0xb4a9c7ce50898b5d, 0xbac6b5ffe89ac7d7, 0x5b933798a162bd0d⟩
/-- Raydium CLMM, `3ucNos4NbumPLZNWztqGHNFFgkHeRMBQAVemeeomsUxv`. -/
def HOP_CLMM : Pubkey := ⟨0xcbcea2bf6093312b, 0x0f9a4060a4b0c492, 0xb80013603f032804, 0x872e60f39cf9fcb3⟩

/-! ### The Pyth sources: mint, feed id and push account belong together, and only these are served -/

/-- `JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN`. -/
def JUP : Pubkey := ⟨0xde3510ccc7d97904, 0xd7098cb49ef91172, 0x562e9edf5bdf2b0b, 0x2733eaa2b5fba1b8⟩
/-- Feed SOL/USD, `ef0d8b6f…280b56d`. -/
def SOL_FEED : Pubkey := ⟨0xa4eb2cda6f8b0def, 0x39dad195405da11d, 0xbcc7c6d08e2f0d2a, 0x6db580c2c8fa4c0f⟩
/-- `7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE`, the push account of SOL/USD, shard 0. -/
def SOL_ACCOUNT : Pubkey := ⟨0xdfed0d3404473160, 0x248f147224d41f37, 0xacb25e1a6d1a9d8e, 0x43b2d6d57f8bcd3a⟩
/-- Feed JUP/USD, `0a0408d6…830996`. -/
def JUP_FEED : Pubkey := ⟨0x0a38e919d608040a, 0x392019f96050d3ba, 0x1d30826ffa4250ed, 0x960983be52bb480e⟩
/-- `7dbob1psH1iZBS7qPsm3Kwbf5DzSXK8Jyg31CTgTnxH5`, the push account of JUP/USD, shard 0. -/
def JUP_ACCOUNT : Pubkey := ⟨0x516d4a84ff618662, 0xf98b2b9502aa1134, 0xf9392628feb2e302, 0x6864d8529e396dc9⟩

end PerpUpG0004.Price.Ids
