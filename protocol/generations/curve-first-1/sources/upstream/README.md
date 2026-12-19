<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Core, Vault, Matcher and Oracle Adapter (upstream, unmodified)

No source is copied here. `../../build.sh` fetches [Percolator Lean](https://github.com/aeyakovenko/percolator-lean) at `f8be70ef709181b0b70277810abb4c8492057e35` (the `released.curveFirst1` line of `protocol/upstream-pins.json`), checks that its `lake-manifest.json` pins lean-svm `3a065765105f62de10a5e573ae94706f78873771`, verifies both checkouts are clean at those commits, compiles the four modules below with `--certify`, and compares each executable with upstream's own certified index (`Percolator/Verify/TypedCertifiedIndex.lean`).

| Role | Module | Devnet program id | SHA-256 (equals upstream's certified digest) |
| --- | --- | --- | --- |
| Core | `Percolator.Core.Dispatch` | `GsVEwoG25Fo1p2JfDGVBNMtqgE6QfKAfGbjhv3xhU1p5` | `a79323f143268571169ff496118d9e8149e0eb942297a40779e5280d0d947e26` |
| Vault | `Percolator.PercolatorVault` | `8ZFJLsg3EWmcgsPvfNiz9iDochN49pLmTL9648Pu6tL1` | `abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2` |
| Matcher | `Percolator.OracleAmmMatcher` | `98US5haoezTb33Z8gVMGtzZ1gzaNp2m8bhGxuUZ4R8nj` | `763e3465f58fa70bfe94f40ab688420fdfd240a9e89bbb52ea3fa634757990bc` |
| Oracle Adapter | `Percolator.OracleAdapter` | `7VoivZfCRrpxme5eTexLGp7pZpmqhkpTQP2R3N5Wzyq9` | `2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182` |

Instructions, accounts and errors of these programs are defined by Percolator Lean at the pin. The instructions this protocol's exits use are listed in [docs/EXITS.md](../../../../../docs/EXITS.md). Report defects that do not depend on PerpUp's use upstream ([SECURITY.md](../../../../../SECURITY.md)). Licence: Apache-2.0 ([NOTICE](../../../../../NOTICE)).
