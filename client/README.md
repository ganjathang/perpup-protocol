<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Client

Command-line client and library for the PerpUp programs. It has no dependencies. Every transaction is simulated first and sent only with `--send`.

| | |
| --- | --- |
| Runtime | Node.js 20 or newer |
| Network | A Solana RPC endpoint (default `https://api.devnet.solana.com`) |
| Key | A Solana CLI key file, for commands that sign |
| Amounts | Atoms: 1 USDC = 1,000,000 |
| Tests | `node --test client/test/*.test.mjs` |

## Commands

```sh
node client/perpup.mjs info                                              # program ids, DEX, treasury, lookup table
node client/perpup.mjs curve <mint> [--owner <address>]                  # read a curve and your balances
node client/perpup.mjs open <mint> --keypair id.json                     # simulate opening a curve
node client/perpup.mjs buy <mint> 4000000 --keypair id.json --send       # buy with 4 USDC
node client/perpup.mjs sell <mint> all --keypair id.json --send          # sell every share
node client/perpup.mjs reopen <mint> --keypair id.json --send            # 600 s after a freeze
node client/perpup.mjs graduate <mint> --venues 1,2 --keypair id.json --send
node client/perpup.mjs crank <mint> --keypair id.json --send
node client/perpup.mjs start-wind-down <mint> --keypair id.json --send
node client/perpup.mjs clear-dead-leg <mint> [--portfolio <address>] --keypair id.json --send
node client/perpup.mjs resolve <mint> --keypair id.json --send
node client/perpup.mjs claim-resolved <mint> [--portfolio <address>] --keypair id.json --send
node client/perpup.mjs portfolios <mint>                                 # read-only: portfolios with a leg in the market
node client/perpup.mjs resolve-market <mint> --keypair id.json --send     # exit path B in one command
node client/perpup.mjs claim <mint> all --min-quote <atoms> --keypair id.json --send
```

| Option | Meaning |
| --- | --- |
| `--url <rpc>` | RPC endpoint. The client checks its genesis hash against the deployment |
| `--deployment devnet\|<build-receipt.json>` | The deployment to use: Devnet, or a local build as in the [rehearsal](../rehearsal/README.md) |
| `--min-shares`, `--min-quote` | Slippage bounds. Defaults: the quoted amount for buy and sell. **Required** for claims: choose it from the simulation |
| `--accept-zero` | Burn dust shares on purpose |
| `--forfeit-pnl`, `--with-legs` | Claim variants, see [Claims](#claims) |
| `--table <lookup table>` | Address lookup table |

## Quotes

- `buy` says whether the purchase reaches the target and whether the curve then freezes. After a reopen the client's 9-account Buy leaves the curve open at the target, and shares can be sold until it graduates or freezes again. A 12-account Buy with evidence freezes it.
- `sell` quotes a sale whose output rounds to zero as fee 0 and payout 0. It needs `--accept-zero`. An amount of zero shares is refused.
- Both stop before quoting when the curve is not open. `buy` also stops when the reserve already equals the target: Launch would refuse with 900.

## Claims

`claim` reads the vault portfolio and the market in one call before it builds anything.

| State | Result |
| --- | --- |
| Flat vault without unsettled PnL | It sends the 20-account Claim |
| The vault holds a position | It builds nothing and prints why and what the holder can do: wait until the vault is flat, build the transaction by hand, or wind the market down. By hand in an active market: Oracle Adapter crank, Core RefreshLeg of the vault portfolio, 22-account Claim ([docs/EXITS.md](../docs/EXITS.md) C) |
| The vault holds a position and the market is winding down | As above, with the options of letting `resolve-market` finish or building RefreshLeg plus the 22-account Claim by hand (no crank in wind-down) |
| The vault is flat but has positive PnL that is not capital, and the market is winding down or resolved | It builds nothing until that PnL is settled (`resolve-market`, or `claim-resolved` once resolved), because a claim is paid from capital only. `--forfeit-pnl` claims at once without it |
| The vault is flat with such PnL in an active market | The amount is printed and the claim goes ahead |

A position always comes first: while the vault holds one, the PnL rules do not apply.

`--with-legs` builds the 22-account Claim alone and skips these checks. The caller must add RefreshLeg to the same transaction, and in an active market the Oracle Adapter crank before it (in wind-down the crank is refused and not needed). The command does not. On its own the programs normally refuse it while the vault holds a position, but it can execute, for example when another transaction refreshed the leg in the same slot or when the shares redeem no vault share. With `--send` it then burns the shares.

A refusal by the programs is explained by its code, for example Vault 510 when a claim would leave less than five times the initial margin in the vault.

## Sending and outcomes

**Dry runs are unsigned.** A dry run prints the compute units the simulation consumed. Without `--send` the client simulates with all-zero placeholder signatures and asks the node not to verify them, so no endpoint ever receives a transaction that could be broadcast. With `--send` it signs once, sends and follows that one signature. It **never re-signs** on its own.

**Outcomes.**

- Only `confirmed` or `finalized` statuses decide success or failure. An error seen at `processed` may be on an abandoned fork.
- If confirmation is observed but the transaction details cannot be fetched, the result is reported as confirmed with "details unavailable".
- A transaction is reported as expired only when the finalized block height is past its blockhash's last valid height **and** two status lookups with full history, a few seconds apart, both find nothing. The message prints the signature and asks you to check it on an explorer before sending again.
- If the endpoint fails while the outcome is being established, the client prints "outcome unknown, signature …".

| Exit status | Meaning |
| --- | --- |
| 0 | Success |
| 1 | Failure, refusal, or a curve or market that does not exist |
| 2 | Usage error (missing or unknown command) |
| 3 | Outcome unknown |
| 4 | Expired |

## Wind-down: `portfolios` and `resolve-market`

Which exit applies when: [docs/EXITS.md](../docs/EXITS.md).

| Topic | Behaviour |
| --- | --- |
| Discovery | `getProgramAccounts` with `memcmp` filters on Core portfolio accounts (976 bytes; DEX at offset 24; leg slot `i` holds its market at offset `144 + 104 × i + 16`). Some public RPC endpoints restrict this call: use one that allows it |
| Legs | ClearDeadLeg is sent only for legs that hold a position (side not flat and raw basis above zero, the condition Core's ClearDeadLeg requires). Flat legs kept for a residual PnL claim only get ClaimResolved |
| Repeats | A run interrupted halfway can simply be repeated. The fixture rehearsal does exactly that |
| Failures | Any ClaimResolved refusal other than 125 (already settled) makes the command fail and lists the portfolios |
| Scope | Portfolios whose open leg is in this market only (the vault's own, and traders of only this market) |
| Cross-market portfolios | A portfolio with an open leg here and legs in other markets is reported, and the command stops before ResolveMarket. Core may need those other legs refreshed in the same transaction: it checks them when the settlement leaves a shortfall, and the client stops on the conservative side. Try `clear-dead-leg --portfolio` first ([docs/EXITS.md](../docs/EXITS.md) B) |
| Plan without `--send` | It prints the plan instead of simulating steps that depend on each other: the numbered steps the run would attempt for the state on chain, the number of open, flat and not-automated portfolios, and the reason the run would stop. The same planning function, `windDownPlan`, drives both. Each step is simulated first and sent only if the simulation accepts it, so a ClaimResolved for a leg that ClearDeadLeg already removed (Core 125) is not sent |
| Lookup table, treasury | From the [bring-up record](../protocol/devnet/releases/2026-12-18-curve-first-1-bringup.json) |
| Graduation | Needs FEED evidence for the mint, which only the publisher signs. The client only aggregates and graduates with records already on chain |

## Library

| Module | Contents |
| --- | --- |
| [`lib/exits.mjs`](lib/exits.mjs) | Portfolio discovery, the wind-down plan and flow |
| [`lib/claim.mjs`](lib/claim.mjs) | When a claim is built or refused, and the explanation of claim refusals |
| [`lib/solana.mjs`](lib/solana.mjs) | base58, keypairs (Node `crypto` Ed25519), program-derived addresses, legacy and version-0 messages with address lookup tables, signing, JSON-RPC |
| [`lib/perpup.mjs`](lib/perpup.mjs) | The deployment, every address of a curve and its market, and instruction builders on top of the generation's own builders (`protocol/generations/curve-first-1/release/rehearse-*.mjs`) |

```js
import {Connection, Keypair, sendAndConfirm} from './lib/solana.mjs';
import {build, curveFor, devnetDeployment} from './lib/perpup.mjs';

const ids = devnetDeployment();
const conn = new Connection('https://api.devnet.solana.com');
const me = Keypair.fromFile('id.json');
const c = curveFor(ids, 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN');
await sendAndConfirm(conn, [build.reopen(ids, c)], me, []);
```
