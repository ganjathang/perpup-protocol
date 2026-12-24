<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Curve

The Curve sells shares until a mint's target is reached, pays the account named in each sale, restarts a curve nobody holds
shares of and hands a full curve to the pool of the release its holders bought into. The rules are in `../../spec/INTERFACE.md`, sections 0, 2, 5.2, 7, 14 and 15.2. This page says where
things are and how to check them.

The mint of a curve names a coin of the source cluster. `Open` reads nothing of an account at that address, so the coin
needs no account on this cluster. A curve of a coin without a price source can take USDC and cannot graduate until
matching price evidence exists. While it is open, holders sell back. The first time it
fills it freezes and refuses sales (1176); 600 seconds later anyone may reopen it, without price evidence. A reopened
curve permits sales even when it is full again.

| Path | Content |
| --- | --- |
| `PerpUpG0003/Curve/Layout.lean` | Sizes, offsets, magics, limits, error codes |
| `PerpUpG0003/Curve/Support.lean` | Account list, clock, addresses, account creation, checks of token accounts |
| `PerpUpG0003/Curve/Token.lean` | Calls to the Token program and checked counters |
| `PerpUpG0003/Curve/Open.lean`, `Trade.lean` | `Open`, `BuyV1`, `SellV1`, `Reopen` |
| `PerpUpG0003/Curve/Reset.lean`, `Sweep.lean` | `RecoveryResetV1` and `SweepV1` |
| `PerpUpG0003/Curve/Handover.lean`, `Finalize.lean` | `HandoverV1` and `FinalizeHandoverV1` |
| `PerpUpG0003/Curve/Program.lean` | Entry point |
| `generate.mjs` | Writes the identities compiled into the program |
| `testing/` | Test programs in place of the FEED, the Verifier, the Wrapper and a faulty Token program; `faults.mjs` makes the Curve whose last sale keeps the worn price path |
| `proofs/` | Transition model, theorems on the model and on the instructions, checks of those theorems, and the script that runs all |

## Build and check

Needs the Lean toolchain and a built lean-svm checkout at the pins named in `build.sh`, and Node 20 or later. Build output stays
outside the repository.

```bash
./build.sh <lean-svm checkout> <output dir> draft                     # with test identities and test programs
./build.sh <lean-svm checkout> <output dir> release identities.json   # refuses test identities and a wrong Mainnet quote mint
proofs/check.sh <lean-svm checkout>                                   # Lean only
node --test
```

A build fails unless the compiler certifies every program. The executed cases are in `../../harness`:

```bash
../../harness/run.sh --config ../../harness/candidates/curve.json
```

## Theorems

`proofs/CurveModel.lean` states them about a model of the instructions, not about the compiled program; no theorem connects the two.
Its header lists what the model leaves out: signatures other than a seller's, accounts and addresses, funding, the signed terms of a purchase, the checks
of config, release and evidence at a handover, the 64-bit limits of held counters and payments, and the answers of Verifier and Register.

| Obligation | Theorems | In plain words |
| --- | --- | --- |
| TH-4 | `th4_no_handover_between_transactions` | A successful transaction never leaves a curve in the handover phase |
| TH-5 | `th5_graduation_moves_reserve_and_buffer` | If the finalisation succeeds, the vault holds exactly target and buffer more than at the handover, the share supply is unchanged and the pool has the share authority |
| TH-7 | `th7_holders_can_empty_the_curve`, `th7_no_holders`, `revoked_owner_may_burn`, `th7_complete_funding_freezes`, `th7_price_path_bounds`, `th7_graduated_is_final`, `accepted_purchase`, `full_curve_refuses` | Assuming the reopening delay has elapsed where it applies and the Token program accepts a signer for the whole balance of every share account (an owner who is also the recorded delegate with a smaller approval must revoke it first; `revoked_owner_may_burn`): one reopening and one sale per share account, not per person, bring the curve back to its opening state (`AtOpening`), in which it accepts a purchase that raises the reserve and mints shares. The last instruction of that sequence sells the supply that is left, and its quote account receives the whole reserve less the sale fee. Without shares, a reopening after the same delay and a recovery reset do the same. The next purchase that completes the target freezes the curve. `virtualQuote x virtualShares` never falls below its opening value, so at least 3,800 virtual shares per quote atom of the target are left, whatever is burned outside. A graduated curve stays graduated |
| TH-9, Curve part | `th9_outside_keeps_the_curve`, `th9_terms_never_change` | Nothing outside the Curve changes target, fee, reserve or price path |
| TH-11 | `th11_ledger`, `th11_ledger_modulo`, `th11_lifetime_counters_decide_nothing`, `th11_transit_escrow_bound`, `th11_transit_escrow_exact`, `th11_sweep_keeps_reserve_and_buffer` | The ledger of section 5.2 holds in every reachable state, for the stored lifetime counters modulo 2^64, and no step depends on one of them. During a handover the escrow holds at least the recorded amount; in a handover that finalises it holds exactly that amount throughout. A sweep leaves the reserve and the buffer |
| TH-13 | `th13_full_curve_holds_buffer`, `th13_buffer_recorded`, `th13_only_a_handover_pays` | A full curve holds the buffer in fees; a handover pays it once |
| TH-27 | `th27_*` | The reserve never exceeds the target, a sale never pays more than the reserve, a sale raises the named quote account by exactly the payment less the fee, for the last shares the whole reserve less the fee, and buying and selling at once gains nothing. The sale of the last shares and the recovery reset leave the opening price path and `reopened = 0` |
| TH-30 | `th30_one_share_mint`, `th30_only_an_authorised_sale`, `th30_no_new_approval`, `th30_reserve_stays` | A curve keeps its share mint and nonce 0. Inside the Curve only a sale lowers the balance of a share account, with a signer the Token program accepts for that amount (`MayBurn`); the Curve itself gives nobody such a right. While shares exist only a sale and the handover take reserve out |
| TH-31 | `th31_minted_per_quote_atom`, `th31_share_conditions_hold`, `th31_kept_purchases_cover_the_target` | A purchase of `n` atoms net mints at least `190 x n` share atoms, and only the buyer's own minimum can refuse it for its shares. Holders who buy for `ceil(target / 190)` net together and keep the shares guarantee one share atom per quote atom of the target, whatever others burn |
| TH-32 | `th32_funded_curve_is_bound`, `th32_step_keeps_the_binding`, `th32_funded_pool_goes_only_to_its_release`, `th32_only_an_older_release_is_overtaken`, `th32_overtaken_curve_keeps_its_rights` | A curve with shares is bound to a release. As long as it never runs empty, no step changes the binding, and a handover or graduation names exactly that release, whatever is activated meanwhile. Only a curve bound to an older release can be overtaken, and its holders can still do everything they could before |

### What is proved about the instructions themselves

**What a user can rely on.** The functions that the program calls for a sale, a purchase, a reopening, a recovery reset
and a sweep do only what is listed below, and ask the Token program only for the listed movements. A trade, a reset and
a sweep run only with the classic Token program and the quote mint compiled into the program. What is assumed and not
proved is listed at the end of this section.

- **A sale** requires an authorised signer and honours the instruction's minimum. Zero requires explicit acceptance in
  that instruction. The fee is at most the pool's stored rate, rounded up to the next atom. On very small amounts that
  rounding is large: two atoms can cost one in fees.
- **A purchase** charges the stored rate on the price, rounded up, and gives at least the shares the instruction asks for.
- **A reopening** moves no money and works only after the waiting time.
- **A recovery reset** works only when no share exists, and moves the remaining reserve into the pool's own fee escrow.
- **A sweep** can be started by anyone and pays only the treasury, only what is above the recorded reserve and above the
  fees kept for the insurance buffer.
- **A handover** takes money out only of a pool that is full.

**Where the money of a sale goes.** The signed instruction names the quote account, and it need not belong to the
seller. Whoever's signature the Token program accepts for burning the shares therefore chooses it: the holder, a
delegate of the share account, or a program that was given the holder's signature and calls the Curve with it. This is
what INTERFACE.md section 7.3 describes. A client should show the receiving account before the user signs.

`proofs/CurveHandlers.lean` is about these functions, with their reads and writes of accounts. In each theorem whose name
ends in `_runs`, every call the function makes is listed: what is not listed does not happen. Each listed call names the
accounts of the instruction by their position, and at the moment it is made those accounts still have the addresses they
had when the instruction started (`Stable`, which rests on the runtime rule `AddressesKept`).

| Theorem | Function | What it states |
| --- | --- | --- |
| `sell_runs` | `sell` | Orders: burn the shares named, the amount less the fee from the pool's escrow to the quote account named, the fee into the pool's fee escrow. Success means: the seller account signed; the pool was filling; share mint and escrows are the pool's; Token program and quote mint are the compiled ones; the payment reaches the minimum; a payment of zero had the accepting flag; the amount is at most the recorded reserve; fee at most the rounded stored rate; payment and fee add up to the amount; the receiving account passed `PayoutAccount`. With `Shielded`, the recorded reserve falls by exactly that amount |
| `buy_runs` | `buy` | Orders: price into the pool's escrow and fee into its fee escrow from the account named by the buyer, shares minted to the account named. Success means: the buyer signed; the pool was filling; pool accounts, Token program and quote mint as above; at least the stated minimum of shares; fee exactly the rounded stored rate; with a stored rate of at most 100 % (a pool opens with 0.8 to 1.1 %) price and fee together stay within the stated maximum. With `Shielded`, the recorded reserve grows by exactly the price |
| `reopen_runs` | `reopen` | No calls. Success means: the pool was frozen; the chain's clock is not before the time of freezing and at least the delay past it; afterwards it is filling and the recorded reserve is unchanged |
| `reset_runs` | `recoveryReset` | Orders the recorded reserve only from the pool's escrow into its fee escrow. Success means: the pool was filling; the share supply was zero; share mint, escrow, fee escrow, Token program and quote mint are the pool's and the compiled ones; the recorded reserve ends at zero |
| `sweep_runs` | `sweep`, curve not graduated | At most two payments, both to the given account of the treasury: what the reserve escrow holds above the recorded reserve, and what the fee escrow holds above the kept fees. Success means: both escrows are the pool's; the reserve escrow held at least the recorded reserve. With `Shielded`, that record is unchanged |
| `handover_full` | `handover` | Success means the recorded reserve equals the target. It lists no calls and says nothing else |

### Who can order money out of the reserve escrow

The reserve escrow is a token account whose owner is the curve's own address, so the Token program moves money out of it
only on an order signed by the Curve for that curve. That is how the runtime and the Token program work, and it is
assumed, not proved. These are the instructions of the Curve, read from `Program.lean` and the handlers:

| Instruction | Who may call it | What it orders out of the reserve escrow | Receiver | Status |
| --- | --- | --- | --- | --- |
| `SellV1` | a holder or delegate of shares, signing; it burns shares | the price of those shares less the fee, and the fee | the quote account the signer names; the pool's fee escrow | proved (`sell_runs`) |
| `RecoveryResetV1` | anyone, once no share exists | the whole recorded reserve | the pool's fee escrow | proved (`reset_runs`) |
| `SweepV1` | anyone | the surplus above the recorded reserve | a quote account of the treasury | proved while not graduated (`sweep_runs`); the graduated case is open, its recorded reserve is zero |
| `HandoverV1` | the pool of the release the holders bought into, signing; full pool only | the whole recorded reserve | an empty account of that pool | that the pool is full is proved (`handover_full`); amount, signer and receiver are read from the source, open |
| `BuyV1` | a buyer, signing | nothing; it pays in | | proved (`buy_runs`) |
| `Reopen` | anyone, after the waiting time | nothing | | proved (`reopen_runs`) |
| `Open` | anyone | nothing; it creates the escrow and calls the Register without it | | read from the source, open |
| `FinalizeHandoverV1` | anyone who pays, in the transaction of the handover | nothing; it calls the Verifier read-only and the Register without any escrow, and records a reserve of zero | | read from the source, open |

Anyone can also send quote tokens into the escrow. That adds to its balance and not to the recorded reserve.

### What is assumed and what is not proved

Hypotheses of the theorems, none of them an axiom:

- **`Shielded`**, used for the statements about the recorded reserve after a sale or a purchase and for `sweep_runs`: the
  pool record belongs to the Curve and has its full length, the program passed as the Token program is not the Curve, and
  a call to it changes no byte of that account except its lamports, nor the address held by the Token program account.
- **`AddressesKept`**, used for the addresses inside the listed calls: no called program changes the address of an account
  of the instruction.
- **Which calls these two rules speak about** (`Passed`): only calls that pass the runtime's checks of privileges and of
  the places of the account infos, and whose account infos stand for the account in question or for accounts apart from
  it. Of any other call nothing is assumed. The successful calls whose effect a theorem uses are shown to be of that kind.
- **For the built-in programs of the pinned lean-svm** (its default handler, which models the System and the classic Token
  program) both rules are proved, for every state (`undisturbed_builtin`, `addressesKept_builtin`; `CurveChecks.lean`
  shows the other hypotheses to hold together with them). For any other called program they remain assumptions.
- **Layout** (`Input`, `Near`): the accounts lie above the stack and do not overlap, the instruction data lies above the
  stack, and the data of a purchase does not overlap the curve account. That the entrypoint produces this is not proved.
- **Stack:** 2048 bytes free for a purchase or a sale, 4096 for a sweep.

Also assumed: a failed transaction changes nothing, and who may burn shares is the Token program's decision.

Not proved:

- An order is not a delivery. That the Token program moves what it is asked to move is its own property.
- These theorems are about the Lean functions, not the compiled program. The build refuses a program the compiler does
  not certify; that check is not part of these theorems.
- That the stored fee rate stays as the pool was opened with it is shown in the model (`th9_terms_never_change`), not for
  the instructions.
- No theorem chains the steps over a whole history of transactions. The model's `th30_reserve_stays` and `th27_*` cover
  histories, about the model.
- Nothing is proved about the effect of the rows marked open above.

`proofs/CurveChecks.lean` guards these statements against being empty. `hypotheses_met` proves that the hypotheses hold
for a concrete state with a stand-in for the Token program. `#guard` lines then run a sale, a purchase, a reopening, a
reset and a sweep on that state, and for each a broken version of the instruction that contradicts the conclusion. These
runs are tests by evaluation, not proofs. No successful handover is run there.

## The trading charge after graduation

The theorems above end with the pool. The fee for opening a trade in the market is charged by Core. This is what was
found about it, read at percolator-lean `6655750b`, the revision this generation is built with. It adds no claim of our own.

Proved upstream:

- `computeMarginReq_spec` (`Verify/AbstractKernelSpecsCtx.lean`): the function that computes the charge returns
  `ceil(ceil(quantity x mark / 1,000,000) x rate / 10,000)` exactly.
- `fee_rule` (`Verify/PromiseCoreWaveHandlersTradeCore.lean`): charging a fee keeps the invariant of the totals. It does
  not state by how much any total changes.
- `typedChainTrace_preserves_globalInv` (`TypedChainComposition.lean`), with `core_wave_handlers` for its handler
  premise: along traces of upstream's transaction model that start in a state satisfying its invariant, the market rules,
  the trade fee rate among them, stay as they were.

Read in the source, not stated by a theorem found here:

- `creditTradeFee` moves the amount it is given from the capital total to the rewards total.
- The trade handler (`Core/Kernels.lean`) calls the charge function with the market's `tradeFeeBps` and the mark price. A
  new position charges each of the two sides; a hand-over charges the buyer; a risk-reducing close (mode 1) charges
  nothing.
- Market creation refuses a rate above 1,000 bps (`Core/Impl/InitOpsDsl.lean`).
- The Wrapper creates markets with `MARKET_TRADE_FEE_BPS = 10` (`../wrapper/PerpUpG0003/Wrapper/Calls.lean`,
  `../policy/PerpUpG0003/Policy.lean`).

So "a trader's capital falls by at most the advertised rate" is not proved: no theorem found ties the handler's effect on
a portfolio to that rate, and none says the market was created with 10 bps. The charge is on the value at the mark price.
The price a trade executes at, with the Matcher's spread, is a separate cost that these statements do not bound.

## Traps

- **Only `startCurve` clears the binding and only `buyRelease` writes it.** Nothing else may touch `release` and `headVersion`: with
  either of them wrong a full pool goes to a release its holders did not choose, or to none.

- **Lifetime counters wrap.** `feeAccrued`, `ownerlessAccrued`, `paidFees`, `paidOwnerless` and `paidDonations` are raised modulo
  2^64 and never refuse an instruction. A reader that shows them must not take one as a proof of what was ever collected or paid: after
  a wrap it is too small by a multiple of 2^64, and only the identities modulo 2^64 hold. Payments use `feeHeld`, `ownerlessHeld`,
  `reserve` and token balances, which stay checked. A wrap needs about 1.8 x 10^19 atoms in one curve.
- **Creations and sweeps check everything first.** `Open` checks every new address and every funding target before it
  creates anything. `SweepV1` reads both escrows and computes both payments before the first transfer. Keep that order when changing them.
- **Shares can be burned outside the Curve.** The Token program lets every holder do it. The price path does not see such a burn, so
  `virtualShares + supply` falls below its opening value until the last shares are sold or a recovery reset runs; both write the opening
  values. Do not derive one of the two fields from the other.
- **A sole holder of a full curve can block its graduation.** With fewer share atoms left than the target has quote atoms the Verifier
  answers 1362. That costs only this holder; after `Reopen` the sale of the rest pays the whole reserve less the sale fee and restarts the curve. The
  contract accepts this state (section 7.5) and the Curve has no code for it.
- **Opcodes 11, 14 and 18 and the codes 1183 to 1188, 1195 and 1196 are retired.** Do not give them a new meaning.
- **The faulty Token program exists for the readback checks.** 1138 to 1141 and most cases of 1189 cannot occur with the real Token
  program.
