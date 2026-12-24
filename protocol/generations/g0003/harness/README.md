<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Generation 3 test harness

Runs program binaries in a local simulator (LiteSVM), one signed transaction per case, and compares every result with a
versioned inventory. Nothing is sent to a cluster.

## Run it

Needs Python 3.10 or later and the Rust toolchain named in `../../rust-toolchain.toml`. Cargo works offline from its cache; if a
crate is missing, the run stops with Cargo's message.

```bash
./run.sh --config candidates/lp.json                             # both runtime profiles
./run.sh --config candidates/lp.json --profile direct-mapping    # one profile
cargo test --locked --offline --release --lib --test tx_size
python3 -m unittest discover -s tools -p 'test_*.py'
```

`run.sh` exits with 0 only when every result matches. The full log and all results are in `output/<suite>-<profile>/`. It uses half of
the processor cores to compile; `--jobs` changes that. A run with other binaries, such as faulty ones, sets `HARNESS_OUTPUT` to a
directory of its own, so that it never replaces the results of the candidate. Plain `cargo test` also starts the case suite, which needs the environment
that `run.sh` sets.

| Path | Content |
| --- | --- |
| `candidates/` | Program paths per role, the fixture directory and the expected hashes of one candidate |
| `fixtures/` | Program identities compiled into those binaries |
| `inventory-<suite>.json` | Every case of a suite: id, kind, what it proves, expected result |
| `tests/register/`, `tests/feed/`, `tests/curve/`, `tests/graduation/`, `tests/lp/` | The cases and their helpers |
| `second-release.json` | What the second release of the `x1` suite has of its own |
| `tests/shared/` | Runner, sequences and the platform state that several suites use |
| `src/` | Simulator with provenance tracking, transaction size tool |
| `fixtures/slots.rs` | Every slot count of the programs, written by `../sources/slots.mjs`; cases name the constant and never a number |
| `accounts/` | Account lists for the size tool |
| `tools/` | Runner, inventory check and their tests |

## Test other binaries

1. Copy `candidates/lp.json` and change the paths of the roles you replace. Paths are relative to the file. No binary
   belongs in the repository; `.gitignore` covers `target/`, `output/` and `*.so` in every subdirectory.
2. If program identities change, point `fixtures` at a directory with the same three files for the new identities.
3. Record the hashes, review them, then run:

```bash
./run.sh --config candidates/<name>.json --record-hashes
./run.sh --config candidates/<name>.json
```

A run stops before the first case when a binary differs from its recorded hash. A program with other instructions, layouts or
error codes also needs its cases and inventory entries changed, in the same commit.

## The Register suite

`candidates/register.json` selects the cases of the Generation 3 Register with `"suite": "register"`. Its roles are the Register and
three test programs in place of the Curve, the Verifier and the Wrapper; all four come from a draft build of `../sources/register`.

```bash
./run.sh --config candidates/register.json
tools/validator_compute.py <path to solana-test-validator>   # compute of ProposeRelease on a local validator, Agave 4.3 or later
```

Cases are in `tests/register/`, the inventory in `inventory-register.json`, results in `output/register-<profile>/`. While working on
one area, set `HARNESS_PARTS` (for example `proposal,activation`) for `cargo test --test register`; the runner needs all parts.

The ignored test `proposal_range` in `tests/register/measurement.rs` prints the units of `ProposeRelease` for 0 to 4 components,
three sets of program sizes and release sequences 1 to 12, as lines that start with `RANGE`. The operator tool takes its compute
limit from this table, so run it again when a program of the release changes size. The sizes come from the binaries of
`candidates/graduation.json`, checked against its recorded hashes.
The Verifier and the Wrapper are the small test programs here, so also measure a proposal of the real bundle (`VRL-001`).
The runner does not start ignored tests. Call it with the variables that `tools/run.py` sets:

```bash
export HARNESS_PROFILE=baseline HARNESS_FIXTURES=<directory with register_ids.rs> HARNESS_RESULTS=<any path>
export HARNESS_REGISTER_ELF=<path> HARNESS_PROXY_ELF=<path> HARNESS_VERIFIER_ELF=<path> HARNESS_WRAPPER_ELF=<path>
cargo test --locked --offline --release --test register -- proposal_range --ignored --nocapture
```

The order of checks is fixed by ladders (`tests/register/order.rs`): each case carries one fault and every later one, and must
return the error of the first. Neighbouring checks with the same error cannot be told apart. Fixtures use the evidence layout of
release R1; `Bundle::generic_layout` is another one.

Not covered: a failed search for a derived address (1202, 1205, 1207 and
1252 at that point); and a program account with another loader tag (1207), which the simulator does not load.

## The FEED suite

`candidates/feed.json` selects the cases of the Generation 3 FEED with `"suite": "feed"`. Its roles are four draft builds of
`../sources/feed`: the FEED, the FEED for a local source cluster, a successor of the first, and the FEED with three publishers and a
threshold of two, which is the Mainnet setting. `FEED-SIGNERS` runs the last one.

```bash
./run.sh --config candidates/feed.json
python3 fixtures/feed/generate_vectors.py   # after a change of ../spec/feed_examples.py; review the difference
```

Cases are in `tests/feed/`, the inventory in `inventory-feed.json`, results in `output/feed-<profile>/`. `FEED-RANDOM` replays
`fixtures/feed/vectors.json`: random rounds with a fixed seed whose results and account bytes come from `../spec/feed_examples.py`.

`FEED-COMPUTE` measures both observation packets and the one-, two- and four-price aggregation packets with and
without a compute price. The priced cases request 1,000 micro-lamports per compute unit and assert the
1,232-byte packet limit.

Not covered: a failed search for a derived address, and 1038, which no FEED instruction can return.

## The Curve suite

`candidates/curve.json` selects the cases of the Generation 3 Curve with `"suite": "curve"`. Its roles are the Curve and the real
Register, four test programs of `../sources/curve` in place of Wrapper, Verifier, FEED and a faulty Token program.

```bash
./run.sh --config candidates/curve.json
./tx-size.sh accounts/graduation-r1.json   # size of a graduation with the account lists of the specification
```

Cases are in `tests/curve/`, the inventory in `inventory-curve.json`, results in `output/curve-<profile>/`. An independent model
(`tests/curve/model.rs`) predicts every byte of the accounts an instruction writes. `CRV-MONEY` runs random sequences with fixed
seeds and checks the ledger after each step; `CRV-LASTSALE` does the same for the bounds of the price path, with outside burns, last
sales and recovery resets.

`price_bound_long` in `tests/curve.rs` repeats the price path sequences with 400 other seeds of 1,000 steps. It is ignored by default
and needs the environment that `tools/run.py` sets.

`CRV-BIND` and `CRV-OVERTAKEN` run activations between purchase, sale and graduation.

Not covered: the real Wrapper, Verifier and FEED, which the graduation suite runs. A graduation here creates no market. The faulty Token program shows that a readback check refuses, not that
the state can occur.

## The graduation suite

`candidates/graduation.json` selects the cases of Wrapper and Verifier with `"suite": "graduation"`. Every program of the transaction
is real: Register, Curve, FEED, Wrapper and Verifier of this generation, and Core, Adapter and Matcher at the upstream pin. The path
of the FEED is a value in that file. `GRAD-FAULTS` starts with a Wrapper or a Curve that has one fault (`testing/faults.mjs` in `../sources/wrapper` and `../sources/curve`), and `WRP-REPLACED`
exchanges a deployed program for one that does nothing. Both have the kind `fault`; the exchange is also marked as constructed, because
no transaction can do it to an immutable program.

The quote mint of the Register, Curve and graduation suites has a freeze authority, as USDC has, and its supply is what the seeded wallets
hold; the fixtures assert that. The DEX has the setting `allowFreeze = 1`. `GRAD-FREEZE` and `VER-RELEASE` also run a
mint without a freeze authority, with the setting 0 and the draft Verifier built for it (`verifier_no_freeze`).

```bash
./run.sh --config candidates/graduation.json
```

Cases are in `tests/graduation/`, the inventory in `inventory-graduation.json`, results in `output/graduation-<profile>/`. While
working on one area, set `HARNESS_PARTS` as for the Register suite.

| Groups | Subject |
| --- | --- |
| `GRAD`, `GRAD-SUPPLY`, `GRAD-SIZE`, `GRAD-COMPUTE` | Complete graduations with every byte they leave behind, supply rule, packet size, units and retry |
| `GRAD-ROUND`, `GRAD-CLOCK`, `GRAD-UNIT` | Rounds of the real FEED, publisher clocks, a second market of the same mint after a real wind-down and resolution |
| `GRAD-FREEZE`, `GRAD-VAULT`, `GRAD-BASE` | Both kinds of quote mint and what its issuer can freeze, tokens sent to the vault, units over all boundaries |
| `GRAD-SWEEP`, `GRAD-BUMP`, `GRAD-FAULTS` | Every byte changed in two ways, other valid addresses, faulty Wrappers |
| `VER-*` | Each condition of the Verifier broken on its own, by direct calls on accounts a real graduation left; `VER-ORDER` breaks each together with the next one of section 15.4 |
| `WRP-*` | The Wrapper's own refusals, their order (11.10) and the funding rule |

`GRAD-COMPUTE` records `maxInvokeDepth` on the successful graduation with the exact compute limit.
The pinned binaries reach depth 3, counting the top-level invocation as depth 1.

`tests/graduation/model.rs` predicts the bytes from the specification with its own literals; it uses neither the policy module nor a
program's constants. A successful graduation is compared with an account list computed before it is sent; of the price account, whose
writer is the FEED, the expected bytes are those Publish alone leaves. The units over 5,000 mints are a calculation, not executions: a
base measured on 12 real graduations plus 1,500 units per bump the Verifier tries. The mint with the most tries is executed.

Not covered: a failed search for a derived address, a real network and its limits, trading on the new market, and a Core that behaves
wrongly in a subtle way.

## The LP suite

`candidates/lp.json` selects the cases of the LP lifecycle with `"suite": "lp"`. Every program is real: the pool comes from a
graduation, prices from the FEED, trades, wind-down and resolution from Core.

```bash
./run.sh --config candidates/lp.json
```

| Groups | What they show |
| --- | --- |
| `LP-REQUEST-*`, `LP-RECEIPT`, `LP-COLLECT-MINT` | What a request stores, and how each component is delivered or stays owed |
| `LP-DEPOSIT-*`, `LP-REDEEM-MATH`, `LP-FORFEIT`, `LP-FRESH`, `LP-MARK`, `OBS-006` | Outcomes against the reference, and what an execution needs before it prices a pool |
| `LP-CANCEL-*`, `LP-QUALREF`, `LP-OUTAGE`, `LP-EXPIRY` | The table of section 11.3 at each boundary, one slot below and exactly at it |
| `LP-TABLE` | Every row of the decision table of 11.3 decided a case. Each cancellation and execution also names its row, found by measuring the accounts |
| `LP-CLOCK`, `LP-OWNER`, `LP-ZERO`, `FEE-ACCOUNTS` | Clock and slot ages at their bounds, refunds to the recorded owner, payments of zero, the accounts of the fee settlement |
| `LP-LOCK-SETTLE`, `SETTLE-*`, `LP-SETTLE-STATE`, `LP-RESERVE`, `LP-EPOCH-MOVED`, `LP-CLOSE` | Locked shares from the reservation to the last lot |
| `LP-MATRIX` | The operations that need no evidence, or no price, for a pool without a position or a market in wind-down |
| `LPJ-*` | Whole journeys: a deposit and its redemption, and three holders through a loss and a gain until no share is left |
| `LP-RESOLVED`, `LP-ORPHAN`, `FEE-*` | Terminal payments, equity without shares, the fee split and the returned buffer. Each `FEE-*` case ends with `ClaimFees`. `FEE-BUFFER` also makes the resolved claims of three winners, and of three winners and the pool, in every order and compares every final balance |
| `FEE-CLAIM`, `ATTR-WIDTH` | The treasury's claim, a frozen treasury that keeps no LP from being paid, and the end of a pool with the fees settled before and after it, with the counters at their width |
| `MARKET-FORMS`, `TOKEN-STATE`, `LP-SIGNED`, `LP-REFMINT` | Closed and malformed market accounts, token accounts in each state, negative times, a reference of another mint |
| `LP-PRECEDENCE`, `LOT-INTERVAL` | A counter is refused before any program is called, also beside a frozen account. Inside another instruction the fee settlement is a unit: that instruction's own counters are judged after it. Three pairs of checks with one code, by where the instruction stops |
| `LP-VARIANT-*` | A Wrapper without one check (`../sources/wrapper/testing/faults.mjs`) and what a holder loses then |
| `CAP-REFRESH`, `LP-PORTFOLIO`, `LP-ISOLATED`, `LP-PACKETS` | New Matcher contexts, assertions about a portfolio, two pools of one DEX, transaction sizes, also of the complete transaction with `Publish` and both refreshes, compared with the same steps sent one by one |
| `LP-ORDER` | Every condition of section 11.10 broken on its own and together with every other one of its instruction. Two conditions with one code are told apart by the compute units used, because the runner records no reads; the row names the pairs it leaves out or cannot tell apart |
| `LP-MATCHER-SPREADS` | Direct initialization of fresh Matcher contexts with the fee-policy spread fixture |
| `LP-ARITHMETIC` | The compiled arithmetic against the reference |

`tests/lp/reference.rs` computes amounts with integers of any length and uses no constant of a program; its own checks run beside the
suite. `tests/lp/decision.rs` takes the results of cancellations and executions from `../sources/wrapper/proofs/decisions.json`. `tests/lp/after.rs` writes down from section 11 what an instruction leaves behind. A successful case compares every byte of
every account the instruction may write, the lamports of all who take part, and the counters with the escrows. A complete transaction in
`LP-PACKETS` is compared in the same way with its steps sent one by one instead of with that model.

`LP-MATCHER-SPREADS` checks `matcherAccepts` from
[spread-matrix.json](../../../../experiments/platform/fee-policy/fixtures/spread-matrix.json).
The cases send 126 spread pairs and 35 boundary rows to the pinned Matcher, using real market, feed and adapter
accounts from graduations. The eight-market boundary supplies one descriptor and account triplet per market.
The encoder rejects negative reduce spread, fractional base spread, and cross beta above the unsigned
16-bit range before submission because the wire fields cannot represent those values.

`KEEP-LPEXEC` and `OBS-001` to `OBS-004` need whole journeys and are part of the exits suite.

Not shown by a test:

- That the reserved lot closes before the request, and that each comparison of balances (1447) stands directly after its call. Any
  other place leaves the same result, so both rest on the source of the Wrapper.
- The order in which accounts are read. The runner does not record reads; the cases show only where an instruction stops.

## The exits suite

`candidates/exits.json` selects it with `"suite": "exits"`. It runs the binaries of the LP suite and follows whole journeys: what a
user pays in, what every step costs in USDC and SOL, and what comes back.

```bash
./run.sh --config candidates/exits.json
```

The exits suite needs Node.js 20 or later. KPR-001 through KPR-003 pass live simulator account bytes to the client keeper planner and execute its returned transactions against the same second books.

**The second books** (`tests/exits/shadow.rs`, `quotes.rs`, `shares.rs`). They start from what the holders paid on the curve and follow
every instruction by their own arithmetic: quotes, fees, margins, settlements, liquidations, the end of a market, and the shares,
requests, receipts and lots of a pool. From the chain they take the clock, the round that the price account shows and whether a token
account can receive; marks, prices of fills, ratios, terms of a request and amounts are never read back. The values of a purchase on
the curve, of the capacity and of an LP decision come from the reference models of the other suites, not from a program.

- Before a transaction is sent the books say whether Core, Adapter, Matcher or Wrapper refuses it, where and with which code. They do
  not know signatures, frozen accounts, rounds and deadlines; the case names those refusals itself.
- After every accepted transaction `compare.rs` compares each number on its own line: free, locked and unpaid money, wallets, escrows,
  shares, open requests, receipts, lots, and every counter of market, pool and Matcher that they need. This includes updates of the
  market. The cases that send single transactions (`PAYOUT-*`, `SOL-TRADE`) do the same. The other `SOL-*` cases follow lamports only.
- After every audit one line of the books, a different one each time, gets one atom more, and the audit must name exactly that line. At
  the end of each journey this is done for every line.
- `BOOKS-TEETH` changes the platform instead: another spread, initial margin, maintenance margin and resolution ratio, written into
  the accounts, and a Wrapper that splits a redemption differently (`split` in `../sources/wrapper/testing/faults.mjs`). The books
  must report the payouts that follow.

In every journey only users and a stranger without a role sign and pay; the wallets of PerpUp sign in no step that is counted. The
publisher delivers rounds except where a case says that it has stopped, and the market a journey starts from is set up beforehand.
Share accounts, trading accounts and second USDC accounts that a user needs on the way are created by that user in transactions, at
the addresses the Associated Token program and `CreateAccountWithSeed` give them, and used from then on. Seeded are only the first
USDC account and SOL of a wallet, and the share accounts of the holders who bought before the journey starts.

The `SOL-*` groups are not journeys without PerpUp. They measure what each action costs and who gets the rent back. The keeper pays
ten of the measured transactions there: the graduation, the sweep of the curve, and the execution of three deposits and five
redemptions. The wallet that starts the pools pays five more: two starts, one unlocking and two payouts of locked shares.

| Groups | Subject |
| --- | --- |
| `PAYOUT-*`, `SOL-*` | Closing with a payout in one signature; the SOL each action needs and returns |
| `LPJ-*`, `OBS-*`, `KEEP-LPEXEC` | Holders of a pool: their journeys, and what stands between them and the money |
| `TRD-*`, `EXIT-ATOM`, `EXIT-MULTI`, `EXIT-DELEVERAGED` | Traders: unpaid profit, haircuts and remainders, several markets, reduced positions |
| `KPR-*`, `EXIT-RELAUNCH` | A large loss of the pool, the buffer, the next market of the same mint |
| `EXIT-NOSERVICE`, `EXIT-WAITS`, `EXIT-FROZEN` | No service of PerpUp runs; waits without a price; accounts frozen by the issuer |
| `COST-*` | Updates after a price move, entry and immediate exit, the end of a market with 1, 5 and 20 traders |
| `BOOKS-TEETH` | A platform that computes wrongly, and what the second books report |
| `GROWTH` | Pools of 10,000 to 100,000 USDC: largest fill, largest position and the first limit |

Where each state of section 19 of the specification is run:

| State | Cases |
| --- | --- |
| Full curve without a price; supply below the minimum; curve without supply | `EXIT-NOSERVICE`; `CRV-FULL-BURN` in the curve suite, its refused graduation in the graduation suite; `CRV-RECOVERY` in the curve suite. The users pay for every step |
| LP request without or with a newer price | `LPJ-004`, `LPJ-005`, `OBS-005`, `OBS-006`, `OBS-008`, `OBS-009`, `EXIT-WAITS` |
| Destination closed, missing or frozen | `OBS-011` to `OBS-014` |
| Vault or an escrow frozen | `EXIT-FROZEN` |
| Trader with the mark behind the price, or without a price | `COST-CATCH-UP`, `EXIT-NOSERVICE` |
| Locked shares: position open, price old, wind-down, unpaid profit | `OBS-001` to `OBS-004`, `EXIT-NOSERVICE`, `OBS-010` |
| Nobody updates the market; operator or publisher lost | `LPJ-006`, `OBS-007`, `EXIT-NOSERVICE` |
| Trader with unpaid profit; resolved market with open claims | `TRD-001`, `TRD-002`, `TRD-004`, `EXIT-NOSERVICE` |
| Several markets, a shortfall, a reduced position | `TRD-003`, `EXIT-MULTI`, `EXIT-DELEVERAGED` |
| Taken over, and closed at the cost of the buffer, although solvent | `TRD-005` |
| Unpaid profit as margin for an opening trade in another market | `TRD-006` |
| Treasury unavailable | `LPJ-008` |
| Locked shares settled shortly before a wind-down | `EXIT-NOSERVICE`; the amounts of the specification in `SETTLE-DIFFERENCE` of the LP suite |
| Two-hop market without its WSOL reference | `EXIT-WAITS` |
| Superseded market with open claims | `EXIT-RELAUNCH` |

Not shown by these cases:

- That the books and the programs do not share a misreading of the specification. The books were written from the same text and from
  the upstream sources; the changes of `BOOKS-TEETH` show that a different calculation is noticed, not that no rule is misread.
- The keeper program. In `KEEP-LPEXEC` the harness sends the transaction a keeper would send.
- A mint whose address searches exceed one transaction, and a buffer larger than the claimed reward: no natural sequence reaches them.
- Seconds. The clock runs at 400 ms per slot; a cluster may be slower.

## The suite with two releases

`candidates/x1.json` selects it with `"suite": "x1"`. One Register holds two releases: the first one is the bundle of the other
suites; the second one has its own Wrapper and Verifier, the successor FEED of the `feed` build, another policy, and Core, Adapter
and Matcher under other addresses. Core, Adapter and Matcher are the same binaries in both, because their inputs are the same.

The second Wrapper and Verifier are built from the unchanged sources with the configuration in `second-release.json`: names of the
other program identities, the addresses that follow from them and the policy values that differ. `tools/second_release.mjs` puts
these into copies of the generated modules, checks the Lean and lean-svm revisions against `../../../upstream-pins.json` and writes
both binaries to `protocol/.build/generations/g0003/x1/`. All other roles are the draft binaries the other suites run.

From a clean checkout, with Node.js, Python and Rust as above:

```bash
# from the repository root: every draft binary, and the lean-svm of the pins built
protocol/generations/g0003/build.sh draft <work directory outside the repository>
# from this directory
export PATH="<work directory>/toolchain/bin:$PATH"   # only if build.sh had to fetch the pinned Lean
node tools/second_release.mjs build <work directory>/percolator-lean/.lake/packages/lean-svm
./run.sh --config candidates/x1.json
```

`fixtures/x1/x1_ids.rs` holds the addresses of both releases; `node tools/second_release.mjs ids` writes it after a change of the
configuration. The paths in `candidates/x1.json` point into `protocol/.build`, relative to the file, and `x1.sha256.json` beside it
pins every binary.

| Groups | Subject |
| --- | --- |
| `X1-RELEASE` | Proposal and activation of the second release; which programs a curve of either release accepts; the next epoch of a mint |
| `X1-BOTH` | Markets of two coins in two releases: the older one is left and resolved while the newer one trades |
| `X1-MINT` | One coin with a market in each release, each priced by the FEED of its release |
| `X1-LEAVE` | One coin: its first curve graduates after the activation and a later curve goes into the newer release. The older market is left, wound down, resolved and closed with its publisher stopped, while the newer one trades |

Every market has its own second books (below), audited after each step.

What the last case of `X1-LEAVE` shows about a holder once the publisher of the older release has stopped:

- A request made before the last round can be executed on that round by the holder alone. The Wrapper takes the round for 60 seconds
  after its publication and for 286 slots after its signed slot, whichever ends first; later it answers 1433. In the case Alice
  executes 4 slots after the round, with a position open in the pool: a part is paid and the rest stays locked until the resolution.
- If nobody executed it in that time, a cancellation is refused (1435) until the coin's reference has taken no round for 3,429 slots
  and the request is that old. Then the holder cancels and has the shares back. The case shows the refusal and a cancellation after
  that threshold, not at its first slot.
- A request made after the last round is never executed (1432). The holder cancels it from 286 slots after the request, unless the
  FEED's movement limit is armed at that time.
- The holders redeem the shares they still have after the resolution. Anyone can start the wind-down once Core's last oracle update
  is more than 9,000 slots old; the market resolves when its open positions are cleared.

The case records as metrics the transactions and network fees of holders, traders and strangers on the older market, in total and
after the publisher's stop, the amounts paid and the rent that stays on each account. The publisher's and the keeper's fees before
the stop are not in them.

Not covered: wallet acceptance, interrupted submission and discovery in a client, recovery time on a live cluster, a release with a
different Core, and moving shares between releases.

## What each kind of case means

| Kind | Meaning |
| --- | --- |
| `natural` | Transactions alone reach the state. Balances of outside wallets are seeded. |
| `constructed` | At least one account, sysvar or the clock was written directly. The case shows what a check does in that state, not that the state can occur. |
| `fault` | A program of the transaction is replaced by a faulty one. The case shows that the others refuse its work, what a holder loses, or that the second books report it. The released programs never reach this state. |
| `helper` | A test program runs compiled functions of the program under test, with inputs a transaction may never give them. No instruction of that program is executed. |
| `measurement` | Records numbers. It is no pass or fail statement about behaviour beyond its text. |
| `skipped` | Not executed. `reason` says why. |
| `unresolved` | Executed and pinned, but still open. |

Do not add the kinds up to one pass count.

The simulator wrapper in `src/sim.rs` decides whether a state is constructed; a case cannot claim it. It accepts four direct
writes as reachable: restoring the earlier content, adding lamports to an address without data, allocating zeroed data at an
unused address, and creating or rewriting an account owned by a program that is not deployed. A transaction that succeeds on constructed state marks
everything after it. The rules cannot tell whether an address is program-derived, so review such allocations by hand.

The run fails when

- a result has no inventory entry, or an entry has no result,
- a constructed state is not marked, or a mark is wrong,
- outcome, failing program, instruction, error code or underfunded account differ from the entry,
- a rejected transaction changed an account, or a check inside the case failed. In the Register suite the fee payer counts too: it
  must lose exactly the fee.

A fault, measurement or unresolved case on constructed state carries `"constructed": true`. `condition` and `proves` are text for the
reader; the runner checks that they exist, not that they are true.

### Expectations that name another program than expected

`REV-002` and `REV-005` graduate a second market at 9.90 and at 1,000 USDC. An earlier version expected code 1132 from the Curve.
The Wrapper runs its evidence check before it calls the Curve, so the transaction fails with 914 from the Wrapper.
The Curve's own check is covered by the rollback cases below and above the graduation bounds, which use a Wrapper with its check
disabled.

## Runtime profiles

| Profile | Runtime |
| --- | --- |
| `baseline` | Simulator defaults |
| `direct-mapping` | Mainnet features of Agave 4.3.2 with account data direct mapping, as in the qualified upstream runner |

Both profiles use the same inventory. Rent per byte differs between them, so amounts in lamports differ too.

## Transaction size tool

```bash
./tx-size.sh accounts/graduation.json
```

Builds a versioned transaction from an account list, signs it, and prints its size. Exit code 1 means more than 1,232 bytes,
2 means the list cannot be built. The list names accounts instead of using addresses:

- `payer`, `computeBudget` (`unitLimit`, `unitPriceMicroLamports`), `lookupTables`, `instructions`. The two compute budget
  instructions are added by the tool; do not list them.
- Per instruction: `name`, `program`, `dataBytes` (length including the discriminator) and `accounts` with `account`, `signer`
  and `writable`.
- One name is one account. Names are case-sensitive, and a misspelled name becomes another account, so compare the reported
  number of accounts with your plan. `addresses` can fix the address of a name that does not sign.

Tables are created, extended and activated through the lookup table program, and the runtime loads the signed transaction. A
table that is not active yet, too many account locks or a missing signature is therefore an error, not a size. The programs in a
list are not executed. The suite rebuilds its own graduations with this tool and requires the same size.

## Not covered

- `ClaimFees`, bankruptcy and liquidation.
- The Agave 4.4.1 feature set of Devnet, parallel transactions, account contention, real network limits and real program deployment.
- Real publishers, venues and prices. Signatures are real; the observations are synthetic.
- Core B, Adapter B and Matcher B are the release A binaries under other addresses. No case runs a different Core.
- The byte sweep changes one bit per byte. It does not try other values, and it does not cover the pool and the two escrows that
  the verifier does not read.
- Error codes without an executed rejection: 1111, 1112, 1138 to 1141, 1165, 1200, 1202, 1220, 1300, 1327, 1346, 1400 and 1401.
- Whether a release may be admitted. `qualification` is a synthetic label here.

Seeds of test keys are hashes of public labels
and hold nothing of value.
