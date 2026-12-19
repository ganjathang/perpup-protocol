<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Rehearsal on a local validator

[`rehearse.mjs`](rehearse.mjs) starts its own `solana-test-validator`, loads seven executables through the upgradeable loader with no upgrade authority, and drives real transactions from wallets it generates.

It uses no PerpUp key, service or public endpoint. It refuses a port that is already in use, and it checks before signing anything that the endpoint serves the fresh ledger it created (not Devnet, Testnet or Mainnet).

## Requirements

| | |
| --- | --- |
| Node.js | 20 or newer |
| Agave | An **Agave 4.3.x** release (`solana-test-validator`, `agave-ledger-tool`) on `PATH` or in `PERPUP_SOLANA_BIN=<agave-4.3 release>/bin` |
| Time | Each run waits ten minutes of real time for the reopen delay |

The rehearsal checks the validator version before it starts and stops with that hint otherwise: older validators cannot load the SBPF v3 executables.

**Draft and release builds share one output directory** (`protocol/.build/generations/curve-first-1/`). After the draft build of (a), rebuild with `--profile release` before (b) or before comparing with Devnet. `rehearse.mjs --profile release` and `verify-devnet.mjs --elf-dir` refuse or flag executables whose hashes are not the release's.

## (a) Fixture rehearsal: all seven journeys

Built from the same sources with fixture identities (addresses derived from public labels, which no one holds a key for) and the draft FEED publisher, whose secret is derived from a public label on purpose.

```sh
node rehearsal/draft-manifest.mjs --out draft.json        # writes the file and prints the next command
CURVE_FIRST_GENERATION_JSON=draft.json protocol/generations/curve-first-1/build.sh --profile draft
node rehearsal/rehearse.mjs --profile draft
```

`CURVE_FIRST_GENERATION_JSON` may be a relative or an absolute path: `build.sh` makes it absolute before it changes directory. Builds made with a `build.sh` from before this was fixed, such as the one in the release source commit, need an absolute path: they fail at the end of the build otherwise.

| Journey | Steps |
| --- | --- |
| 1 | Open by an unrelated wallet |
| 2 | Buy, sell part, buy to the target (freeze) |
| 3 | Publisher round, then Aggregate and Graduate in one version-0 transaction with a lookup table |
| 4 | One trade, then the fee-splitter Crank with the 80/20 split observed |
| 5 | Claims by two holders: the last one is refused with Core 108 while the vault margins an open position, and paid after the trader closes |
| 6 | A curve without any publisher: Reopen refused before and accepted after 600 s, then sold out |
| 7 | The validator restarts past the 2,667-slot staleness limit. The client's own wind-down code (`client/lib/exits.mjs`, the `resolve-market` command) finds the market's portfolios with `getProgramAccounts` and runs StartWindDown, ClearDeadLeg for each, ResolveMarket and ClaimResolved. Then the splitter Crank, every LP's Claim and the trader's withdrawal, all by wallets unrelated to any PerpUp key |

The portfolios in journey 7 each have a leg in this market only. Every step asserts balances and state against the curve and claim formulas. The run ends with a conservation check over every quote atom.

## (b) Exit demonstration against the exact release executables

```sh
protocol/generations/curve-first-1/build.sh --profile release                                  # again, if a draft build ran since
node tools/verify/verify-devnet.mjs --elf-dir protocol/.build/generations/curve-first-1/elf   # your build equals Devnet
node rehearsal/rehearse.mjs --profile release
```

It runs the seven release executables (SHA-256 checked against the manifest) at their Devnet program ids, with the release DEX, quote mint address and treasury owner:

1. Open, buy, sell, buy to the target (freeze).
2. Buy refused while frozen.
3. Reopen refused before 600 s and accepted after.
4. Every holder sells out.

**The wind-down path is demonstrated in (a) with fixture identities, not against the release executables.** Wind-down needs a graduated market, and graduation needs FEED evidence signed by the publisher key compiled into the release FEED, which an outsider does not hold. For the same reason journeys 3, 4, 5 and 7 run only in (a). The release rehearsal PerpUp ran before deployment signed that evidence with the real publisher key on a throwaway local validator. That path is not part of this repository.

## Substitutes (recorded in every result file)

- The quote mint is a local 6-decimal mint at the deployment's quote-mint address, with a freeze authority that never acts.
- The DEX account is preloaded zeroed and Core-owned, then initialised by a real InitDex.
- Programs are loaded at genesis rather than deployed by transactions. The test validator records the authority as the System program id, which no key can sign for.
- The reopen delay is waited in real time, because `--warp-slot` moves slots, not the clock.

The result is written to `perpup-rehearsal-<profile>.json` in the system temporary directory (or `--out`).

## Generation 1 local funding rehearsal

Use Node 24 and Agave 4.3.x. From the repository root, set the same five
ELF paths and expected digests as for
[GraduateIntegrationTest.sh](../protocol/generations/g0001/sources/launch/GraduateIntegrationTest.sh).
For each of LAUNCH, FEED, CORE, ADAPTER and MATCHER, export
`PERPUP_GRADUATE_<ROLE>_ELF` and `<ROLE>_SHA256`. Use the full synthetic
builds for the identities in GraduateTest.rs. Run `node rehearsal/g0001.mjs`.

The fresh validator loads all five programs. The runner compares their
bytes with the inputs, creates a local six-decimal quote mint and initializes
the DEX through Core. It opens a 500 USDC curve, buys, sells half the shares,
then buys to the cap. It checks SPL conservation, share supply and freeze.
Add `--graduate` to submit two observations signed by the public draft
publisher, aggregate the FEED and graduate the frozen curve. This checks
the observed records, the exact market feed address on the curve and the
price on both the curve and Core market. Trading and post-migration exit
are outside this CLI. No public network or real funds are used.

For local web tests, import `rehearse` from `./rehearsal/g0001.mjs`.
Pass `{webHolder, afterOpen, rpcPort}` with the base58 public key of a
throwaway browser wallet. The port defaults to 21989. The callback replaces
the CLI trades. It runs after Open with one local SOL, 600 synthetic USDC
in that wallet's associated account and no share account. It receives
`{url, genesis, terms, mint, curve, epoch, publish, graduate}` and must complete its own
assertions before returning. The runner awaits the callback and closes
its validator in a finally block.

Once the browser has frozen the curve, call `await graduate()` to have
the fixture payer run the FEED round and graduation described above.
It returns `{feed, market, portfolio, release}`. Use
`await publish({aggregate:true})` for another round, or `await publish()`
to record observations only. Only the draft message domain uses the Devnet
genesis constant. Both signing and dispatch target the owned local validator.
