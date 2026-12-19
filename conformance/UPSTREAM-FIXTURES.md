<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Upstream byte fixtures

This comparison uses percolator-rattle at `95b49c32c24f08f61b9e608306d5fb8aea4ff7b1` and svm-antt at `c2e6cc17554550dbc2bcf3d65459b849867623d9`.

Both projects are licensed under Apache-2.0. The Core JSON fixtures copy instruction and account literals from percolator-rattle's `src/RefreshFx.antt`. The Reopen exports use the svm-antt account model. See [NOTICE](../NOTICE) for attribution.

Upstream has two fixture generators. `tools/ts_ix.ts` captures instructions from the TypeScript client and `tools/gen_abi.py` combines them with Python `struct` account layouts to produce `src/Abi.antt`. Expected bytes, lamport checks and error codes are derived from the Lean source. For Core RefreshLeg, `tools/gen_refresh.py` constructs the three accounts at the Lean layout offsets and calculates the expected data by stepping through the handler in Python. Its output, `src/RefreshFx.antt`, contains four scenarios and twelve concrete equalities of the form `after (refreshLeg ix db) key ≡ [bytes]`. Each upstream `refl` reduces a handler call on a concrete database. The RefreshLeg oracle comes from sequential Python mutations and is independent of the AnTT handler's final-value expressions. The Python generator does not execute a Lean binary.

## Field mapping

| Upstream | PerpUp JSON | Conversion and coverage |
| --- | --- | --- |
| Fixture names and generator comments | `name`, `description`, `kind`, `rule`, `source` | Each scenario becomes one fixture. `kind: "upstream"` records how the oracle was obtained. `source` pins the commit and both source paths. |
| `Ix.prog` and TypeScript `prog` | `transaction.instructions[].programId`, `programs[].address` | Encode the natural as exactly 32 little-endian bytes, then base58. JSON also assigns an executable role. AnTT selects the handler by name. |
| `Ix.accs` and TypeScript ordered `keys` | `transaction.instructions[].accounts[].pubkey` | Convert keys as above and keep the order and repetitions. |
| `Ix.signers`, `Ix.writable`, TypeScript `s` and `w` | `isSigner`, `isWritable` on each meta | AnTT uses membership by key. SVM message compilation merges privileges by key across metas and instructions and gives the fee payer signer and writable privileges. For these imports there is a single instruction with distinct keys, and its payer is outside the account list. |
| `Ix.ixd` and TypeScript `data` | `transaction.instructions[].data` | Encode the byte list as canonical padded base64. The four imports carry the single byte `10` with no options byte. |
| `Ix.slot` and `slot_ok` | `runtime.clock.slot` | Store the u64 as a decimal string. Validators check the width. The proof field remains on the AnTT side. The serializer takes the slot through `Ix`, outside the input byte image. |
| `Db : ℕ → Account`, default `empty` | `accounts`, each keyed by `address` | A known key maps to the explicit record. Absent keys read as the model's zero-lamport, empty-data, System-owned default. JSON omits absent pre-state accounts and can assert their absence after execution. AnTT's account record has no independent existence flag. |
| `Account.bytes`, `owner`, `lamports`, `executable` | `data`, `owner`, `lamports`, `executable` | Base64, base58 of 32 little-endian bytes, u64 decimal string and boolean, respectively. Field offsets inside account data are unchanged. |
| `ok Db`, `after` / `bytesOf`, `lamOf` | `expect.status`, `expect.accounts`, `expect.unchanged` | JSON asserts all reachable account state, including length and metadata. Upstream assertions select individual fields or accounts. RefreshLeg asserts data for all three accounts. The import carries forward metadata and one lamport per account, consistent with the data-only writes of RefreshLeg. |
| `err n`, `codeOf` | `expect.error` | JSON adds instruction scope and index and distinguishes the Solana error variant from its payload. For example, raw `514` maps to `Custom` with code `514`, and `0x800000000` maps to `MissingRequiredSignature` with no code field. A general converter needs the Solana mapping for built-ins and the special encoding for custom error zero. All four RefreshLeg vectors succeed. |
| Python serializer and `Serial.image` in the ABI checks | Derived from instruction and account records | The JSON format carries the logical inputs. Asserting raw serializer output, padding or byte offsets would require a separate check. |
| Expected CPI descriptors and model callees, including stub success/failure, SPL and Core in `Abi.antt` | Actual role executables and assumed runtime programs | JSON can observe CPI effects in post-state and the top-level result. It cannot assert a particular CPI program, account ordering, data or call count independently, or express an abstract stub. |
| Vault `VaultEnv` and trace fixtures/theorems in `COMPARISON.md` | Fully specified transaction and pre-state | Abstract NAV results, signer/PDA premises, callback policies, trace observations and cross-transaction properties need a separate model or multiple fixtures. The import covers concrete RefreshLeg calls only. |

## Serialized program input

`svm-antt/src/Serial.antt` defines the Agave aligned sBPF v1 input. Every integer field and address is little-endian. A u64 account count precedes these entries in meta order:

- The first occurrence of a key has an 88-byte header. Offsets 0–3 carry `0xff`, signer, writable and executable bytes. Offsets 4–7 are zero in the upstream model. The 32-byte key starts at 8, the 32-byte owner at 40, u64 lamports at 72 and u64 data length at 80.
- The data starts at 88, followed by 10,240 zero bytes of realloc space, zero padding to an eight-byte boundary and an eight-byte rent epoch. Upstream fixes the epoch bytes to zero. A repeated key instead occupies eight bytes with the first occurrence index in its first byte and zeroes in the rest.
- The trailer is a u64 instruction-data length, those instruction bytes and the 32-byte program ID.

`gen_abi.py` checks the image length, headers, a trailer and a duplicate stub against its Python serializer. `Serial` also relates reads, writes and commit to the abstract database. Our runner lets LiteSVM build the image from the message and account records. These fixtures compare program results, leaving per-slot reserved bytes, padding, reallocation headroom and rent epoch outside the comparison. The raw-image checks and the program-result checks cover different interfaces.

## Runtime differences

The upstream ABI and refresh fixtures call models with an instruction and database. They supply no message version, fee payer, transaction signatures, address lookup tables, precompile or compute-budget instructions, full Clock, rent schedule or runtime feature set. Some upstream tests wrap handlers in a commit model that writes only writable accounts, reaps zero-lamport accounts and rolls back on error. PerpUp fixtures ask LiteSVM to execute a transaction, including fees on refusal and runtime account rules. Apparent differences between a handler result and a transaction result can therefore be runtime effects.

Extension fields on the JSON side include a choice of legacy or v0 messages, multiple instructions, full Clock, rent, built-in program declarations, executable reference hashes, explicit account existence and frame assertions, optional byte masks for specification fixtures, and ordered log markers. There is no direct equivalent in the upstream concrete fixture files for these controls and assertions. Neither format establishes equivalence between the AnTT model and sBPF code. An AnTT `refl` check evaluates its model and an ELF replay evaluates its executable.

## Import and replay

From the repository root, pointing at the desired percolator-rattle checkout:

```sh
node conformance/tools/import-upstream.mjs ../rattle
```

The importer uses `git show` at the resolved upstream HEAD commit. It parses the committed `ixR`, the four `Db` definitions and all twelve expected byte literals of `RefreshFx.antt`. It never runs the generator or uses working-tree edits. The upstream checkout is read-only. You can pass a separate output directory as the second argument to compare imports before replacing the suite.

The result preserves synthetic keys 10, 11, 12 and 102, all 1,576 data bytes per case in each state, all three one-lamport balances, the ordered metas and slot 500. The cases are gain realized from the pool, loss with repayment of insurance fronting, gain fronted by insurance and freeing an empty leg. The importer adds a separate synthetic System-owned fee payer with 1,000,000 lamports before and 995,000 after, zeroes the unspecified Clock fields, uses the suite's LiteSVM feature set and rent of 5,080 lamports per byte, and uses a legacy message. The payer never enters Core's instruction. Only RefreshLeg is replayed here, under its synthetic model program ID. Other Core instructions can depend on compiled-in program identities or CPIs.

Run an existing local Core executable in candidate mode:

```sh
conformance/runner/target/release/conformance-runner run conformance/fixtures/upstream-core \
  --elf core=DIR/percolator.so --repeat 2 --require-all --report upstream-report.json
```

The replay report records the executed ELF hash, status and field/byte differences. The fixtures omit reference hashes because their expected results came from the upstream Python vectors. See [FORMAT.md](FORMAT.md) for the provenance fields and [antt/README.md](antt/README.md) for the reverse direction.
