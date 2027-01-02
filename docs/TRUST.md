<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Trust model

What the programs guarantee on their own, what they depend on, and what happens when a dependency fails. Addresses are in [DEPLOYMENTS.md](DEPLOYMENTS.md).

## Next version, not deployed

[Its source](../protocol/generations/g0004/README.md) is in this repository. It is in development and under review. It must not be released yet: there is no release build and no keeper ([Not here yet](../protocol/generations/g0004/README.md#not-here-yet)).

### What the next version relies on

| On | For |
| --- | --- |
| Its Register, Curve, Wrapper, Verifier, price program and matcher | Custody, accounting and the price record ([sources](../protocol/generations/g0004/README.md)) |
| Upstream Core and OracleAdapter at the pinned commit | Margin, liquidation, wind-down, resolution and the market's mark ([build](../protocol/generations/g0004/README.md#build-and-test)) |
| A pool of Raydium (AMM v4, CPMM or CLMM), Orca (Whirlpool), PumpSwap or Meteora (DLMM or DAMM v2), two such pools over wSOL (the wSOL / USDC one from a list of three), or Pyth's push account of SOL or JUP | Prices. No key of PerpUp signs one: anyone has the [price program](../protocol/generations/g0004/sources/price/README.md) read the source |
| Somebody sending that reading | A price is as current as the last one sent; a trader or a holder can send it themselves |
| The quote token and its issuer | Token balances; the issuer can freeze accounts ([frozen accounts](../protocol/generations/g0004/README.md#suites-for-the-wait-the-freeze-and-the-deposit)) |
| A Solana node, your own or public | Leaving without a PerpUp service ([exits](../protocol/generations/g0004/README.md#getting-out-with-a-key-and-a-public-node)) |

### What is proved for it

The theorems are about Lean source and models, under a model of the Solana runtime. None is about the compiled programs.

About the programs. Each holds for accepted runs or for what a run may order, under its account premises ([Proved](../protocol/generations/g0004/README.md#proved), [the pool's shares](../protocol/generations/g0004/README.md#the-pools-shares)):

- A market start takes the recorded reserve, buffer, pot and pool part out of the curve's two escrows. The reserve becomes the pool's capital with as much of pot and pool part as the share supply above the target leaves room for, and in a fair launch at most the curve fee rate of the target. The market's buffer grows by the rest from its value after the handover. Premise `Ran`: `graduate_joined`.
- An accepted purchase, sale or reset of the Curve changes the five counters of the fee escrow together by exactly what it orders into and out of that escrow, and a sweep pays nothing that the curve holds for holders, pool or buffer: `buy_pays`, `sell_pays`, `reset_pays`, `sweep_pays` ([the curve's money](../protocol/generations/g0004/README.md#the-curves-money)).
- In one unbroken phase history of a curve account, it hands its reserve over at most once: `hands_over_once`.
- A curve opens with the coin, target, curve fee and trading fee that were signed and that its address was made from, or not at all. Premise `SystemSizes`: `opened_with_signed` ([An offer](../protocol/generations/g0004/README.md#an-offer-a-coin-with-its-terms)).
- A curve opens only on a finished record of the price program that prices its coin, at the address that its offer names: `opened_on_source`, about the bytes of the account as the instruction found them. That its pools or Pyth account stay the same afterwards is `names_stay`, about an account that is alive in a history that the price program of the same deployment reached ([price program](../protocol/generations/g0004/sources/price/README.md#proved)). `Reopen` reads no price account again: it keeps the one of the record, `reopen_keeps`.
- An accepted market start found the market with the trading fee of its data, from 10 to 1,000 basis points, and the pool with the capital that they name: `graduation_terms`. That the data hold what the curve recorded is how the Curve makes the call, and a harness run.
- A reservation and a market start on the same market have the same curve account, epoch and number, if their address seeds do not collide: `serves_own_curve`.
- Under the theorem's premises, anyone can wind down and resolve an active, unused market with a stale price. With nothing else touching the market between these calls and the close, it closes and returns the rent to the recorded payer exactly if buffer and insurance started empty: `closes_iff_empty`; for a reservation `reserved_closes`, premise `Called`.
- An accepted redemption in a running market pays at most the pool's capital, and after a payment the equity still covers the initial margin and the reserve, each on its own: `paid_from_free`. In the figures read after Core's refresh, the reserve covers 333% of the value of the pool's own position, as the program computes it, and, while anything is open in an active market, four times the larger open side and two and a half times the ceiling per side, at the market's mark, and 1.025642 USDC: `reserve_left`. If anything is open at the entry, the market's mark at that moment is the price in the price account: `redemption_at_mark`. That Core's refresh leaves the mark, the open sides and the market's status as they are is not proved. That a later close finds enough money in the pool is tested in some states, not proved ([the pool's shares](../protocol/generations/g0004/README.md#what-is-proved-of-the-pools-shares), for this and the next six).
- Shares burned and shares returned are together the shares asked for, and the shares are burned at the rate of the payment: `worth_numbers`. Premise for a pool without equity: it has that many shares.
- The equity for each share that stays does not fall through a redemption, the exit fee included. It is the booked equity after the fee settlement; Core's later margin changes are not covered: `no_dilution`. The same holds for what is left of that equity at the look: `no_dilution_at_look`.
- The signed least payment and the signed most gain to give up hold for the paid part in proportion, and a part or a payment of nothing is taken only if the holder allowed it: `signed_bounds`.
- A request 1,500 slots old or older, or in a market that is not active, is only returned: `Accepted.late`.
- An accepted execution at a price by anybody but the owner of the request fills it within its signed limits: `Accepted.filled` for a redemption, `deposited_by_user` for a deposit. The way from the mark to the look then costs the owner at most the exit fee's part, 0.2%, of what the shares are priced from at the mark: `Accepted.near`, `deposited_near`.
- Minted shares are worth at most their cost, at the equity, unpaid gain, buffer and rise up to the look that the execution read: `deposited_fair`. A deposit or redemption request orders exactly the named amount into its escrow: `deposit_takes`, `redeem_takes`.
- A payout to a user is ordered only to an account of the entitled person, at the point of the run that the theorem names: `paid_or_owed`.
- After any history of the Wrapper's instructions, on this pool or others, a pool names the same accounts as at its start and its release escrow has lost nothing, under the premises listed there: `fresh_stays`. No statement adds up payments over several instructions.
- An accepted portfolio assertion checked the selected conditions on the given portfolio and market: `accepted_holds` ([A trade bound to a portfolio](../protocol/generations/g0004/README.md#a-trade-bound-to-a-portfolio)).
- An accepted `AssertEmptiedV1` found no share in circulation and none waiting or owed: `emptied_on_chain` ([A new curve](../protocol/generations/g0004/README.md#a-new-curve-after-an-emptied-pool)).
- After an accepted opening and any number of accepted instructions of the Curve, the record still holds the terms that were signed: `signed_terms_stay`. The premises are that the System program gives the new account the length that is ordered, and that the chain keeps the data of an account between transactions.
- A curve of the other kind has another address, if different digests and seeds give different addresses: `kind_apart`.
- An accepted handover found a vault and a price account that are the release's and the curve's, and at the places that the release declares a time and a slot that are recent: `handover_sound_from_loader`.
- In a fair launch an accepted purchase orders `n` base units into the reserve and the mint of 200 `n` shares, and an accepted sale of 200 `n` shares, unless they are all shares, orders their burn and the payment of `n` less the fee, if 200 `n` fits in 64 bits: `fair_purchase`, `fair_sale`. That the Token program carries out an order that it accepted is its own part.
- **A holder's request for a redemption is accepted, and so is the cancellation of one that waits**, if the accounts are what they stand for and the waiting time is over (`Asks`, `Cancels`): `request_goes_through`, `cancel_goes_through`. Two separate examples, a request and a cancellation, meet every premise: `request_accepted`, `cancellation_accepted`. Their accounts hold only the fields that the two instructions read.
- **A holder's sale is accepted while the curve is open, and a curve that has been frozen for 600 seconds opens again for anybody**, for both kinds of curve: `sell_goes_through`, `reopen_goes_through`. For a sale (`Selling`) the seller holds the shares, the curve issued at least as many, the escrows hold what the record says, its carry is below five, the three token balances are together below 2^63 and the signed minimum is met; for a reopening (`Reopening`) the record is writable and the times fit in their words. One of each that meets every premise is written out: `sale_accepted`, `reopening_accepted`.
- While that pool and its share mint are stored as then, no accepted instruction of the Wrapper on it makes a call that mints: `no_share_after_assertion`. That is any call to the Token program whose data begin with 7, 14 or 255, whatever the number of accounts; that its other orders raise no supply is assumed.
- For every instruction of Wrapper, Verifier, Register and Curve, an accepted run from the state of the model's loader is the run of its function ([From the loader](../protocol/generations/g0004/README.md#from-the-loader-to-a-function)).

About models and rules:

- Register ([model](../protocol/generations/g0004/sources/register/proofs/RegisterModel.lean)): a proposed release is eligible after the notice (`th10_notice`). The head changes only when the operator activates an eligible pending release (`th10_head_changes_only_by_activation`). A market record's bindings never change (`th6_bindings_never_change`). At most one curve holds the slot of an offer, the one of its last epoch, whatever other offers of its coin do (`th1_one_curve_holds_the_slot`). A curve that a newer release overtook has no slot; while it has holders it still takes purchases under the release it is bound to.
- Matcher ([proofs](../protocol/generations/g0004/sources/matcher/README.md#proofs-proofs)): with fitting settings and a valid request, a fill that reduces the pool is quoted unless it waits for a look (`reduce_always_quoted`, `unlooked_refused`), and no quote is better for the taker than the mark (`mark_or_better`). These are statements about the quoting rule. Execution still depends on the program's checks and on Core. What the matcher promises, and the lines of Core it rests on, are in one table ([promises](../protocol/generations/g0004/sources/matcher/README.md#promises)).

### What is assumed for it

- A called program runs on the inputs it was given, and the caller gets back what it wrote ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The Wrapper's calls to Core are accepted Core calls. For those it is proved that margin, position and unpaid gain stay in a fee settlement, a deposit of a cost and a payment ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The validator's loader makes the state of the model, within its size limit `Small` ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The Token program keeps account lengths in the handover (part of `Ran`) and moves or mints exactly what an accepted call orders (`Exact`). The System program gives a new curve record the length that the opening orders (`SystemSizes`) ([opening](../protocol/generations/g0004/README.md#proved)).
- Where a theorem says that an instruction is accepted, the Token program answers a transfer or a burn as the runtime model's does, and for a request the System program creates the account as the model's does. That the deployed programs do so is not proved ([What is assumed](../protocol/generations/g0004/README.md#what-is-assumed)).
- The accounts and the data of an instruction have sizes that the runtime allows (`Small`).
- A price, a mark or a look is the number that the account holds. No theorem says that it is what the coin is worth.
- The validator's SHA-256 call returns what the model computes, and two different offers do not have the same digest ([Conditions](../protocol/generations/g0004/README.md#proved)).
- Different seed bytes under one program do not give the same address, across the bumps considered ([Conditions](../protocol/generations/g0004/README.md#proved)).
- The validator keeps its rules: only the owning program changes an account's data directly; only the program an address is derived for can first sign for it, and a program it calls can pass that signature on; a failed transaction changes nothing in the protocol's accounts, though its fee is paid and a durable nonce can advance.
- The lean-svm compiler translates the source faithfully. `--certify` is a check of the build, not a proof about a given binary ([Proofs and compiler](#proofs-and-compiler)).

### What is only tested

Harness runs with the built programs; they show the run states and nothing else ([What is checked](../protocol/generations/g0004/README.md#what-is-checked-and-how)).

- The way out of the pool against a reference model, and a seeded search over deposits, redemptions, trades and prices ([`lp/reserve.rs`](../protocol/generations/g0004/harness/tests/lp/reserve.rs), [`lp/search_shares.rs`](../protocol/generations/g0004/harness/tests/lp/search_shares.rs)).
- What a frozen account blocks ([`frozen.rs`](../protocol/generations/g0004/harness/tests/frozen.rs)).
- Leaving one market in different orders ([`orders.rs`](../protocol/generations/g0004/harness/tests/orders.rs)).
- Exits with a key and a node ([`exits`](../protocol/generations/g0004/harness/tests/exits.rs)). Against the public Devnet node, this client ran on the released Generation 3 programs, without signing, and only part of the exits ([run](../protocol/generations/g0004/README.md#run-against-the-public-devnet-node)).
- A failed graduation leaving nothing behind, and graduation despite the tested transfers and reservations of strangers ([`graduation`](../protocol/generations/g0004/harness/tests/graduation.rs)).

**Not run:** an adapter without a quote feed; the custom, Chainlink and Switchboard formats; against a real node, the command line of the exits with `--send`, and its commands for the holdings that no listing showed ([run](../protocol/generations/g0004/README.md#run-against-the-public-devnet-node)).

### Its limits

**Pool shares**

- A deposit is at risk as a whole. The pool is the other side of its traders: an adverse mark move costs a fixed pool position roughly its size times the move, subject to Core's accounting and rounding. The per-step and per-quote limits do not bound the total loss. The money held back against margin limits what can be paid out, not what can be lost ([reserve](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpMath.lean)).
- The buffer is not a promised amount. Before the resolution Core pays from it what a closed position cannot pay, as far as it reaches ([`Portfolio.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/Portfolio.lean)). After the resolution the pool gets what is left.
- **You may not get out in full, and there is no date for the rest.** While the market runs, a redemption is paid from
  what is free: the capital that Core lets leave, and no more than the pool's money above the reserve. While anything
  is open in the market, the reserve is four times the larger open side or two and a half times the ceiling per side, at
  the mark, whichever is more, at least 1.025642 USDC, and at least 3.33 times the value of the pool's position. One small open position of
  anybody holds back the part of the ceiling. It goes to whoever executes first. The rest of your shares stay yours.
  Smaller or closed positions, a gain, deposits of others or the resolution free more; positions that grow can leave
  nothing free. The exit client's
  request takes what is free; in full or nothing is your choice. An exit fee of 0.2% of the payment stays in the pool,
  but not for the last shares and not after the resolution. The reserve limits what can leave, not what can be lost. A
  request that cannot be filled as signed waits, at most 1,500 slots: anyone's execution can still fill it within its
  signed limits while the look is near the mark, and its owner's at any look. After a move of the price of 10% others wait
  80 to 90 seconds, after 30% about all of those slots, and somebody who disturbs the price in every slot can hold off
  others' executions. Its owner gets back what went in by executing it, and anybody else's execution is refused. Once those
  slots are over, or the market stops running, anyone can return it. A position needs at least one USDC of margin.
- **A deposit signs the most that leaving at once may cost**
  ([rule](../protocol/generations/g0004/README.md#the-pools-shares)). The figure covers the unpaid gain, the buffer and
  the exit fee at the values of the execution; above it, the deposit is not taken and waits. With `--slippage`, 3
  percent by default, the exit client builds no deposit while the pool needs more, and it signs a least number of shares
  by the same part. If it cannot read the pool's value, it asks for that number (`--min`);
  it then signs amount times slippage without this check, and the program holds that limit. An explicit `--max-loss` is
  signed as given. The figure does not cover trading results, later changes of the pool's value, or whether the money is
  free when you want it. A gift to the buffer can lift the figure above the signed one; the gift stays in the buffer.
- In a running market, pricing a deposit or redemption needs a fresh, usable publication of the price account newer than the request, even when the pool is flat. For a redemption the price must also be Core's mark while anything is open in the market, by anybody; for a deposit, if the pool holds a position ([execution](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpExecute.lean), [check](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpMarket.lean)). A source that nobody reads, or that cannot be read, stops this pricing. While the pool of a market priced from a pool holds a position, the execution also needs a look of its own slot, which anyone can take in the same transaction, and prices the shares at the worse of the mark and that look ([rule](../protocol/generations/g0004/README.md#the-pools-shares)). A look shows what the source says in that moment, not that this is the true price. A price from Pyth has no looks: while such a mark still follows its price, shares are priced at the mark. Fills that reduce the pool are quoted on the stored mark until it is 9,000 slots old, at the worse of the mark and a look of their slot, and 1 to 150 slots after a look only with a new one; additions wait.
- Shares paid out in a running market give up their part of the pool's unpaid gain and of the market's buffer. Before you sign a redemption request or its priced execution, the exit client shows the mode (in full or nothing, or take what is free), the least payment and the largest unpaid gain given up for all requested shares, and an estimate at the current mark: the shares burned and kept, the payment, the exit fee, the unpaid gain and buffer given up, and both limits in proportion to the shares burned. Where burning the last shares would leave money in the pool, the estimate names the shares to keep as plain fields (`sharesToKeep`, `sharesToKeepCapped`). If it cannot estimate, it says why. `maxForfeit` bounds the unpaid gain in proportion to the burned shares. The buffer given up has no signed limit. Shares that stay keep their part ([summary](../protocol/generations/g0004/client/summary.mjs), [pool values](../protocol/generations/g0004/client/pool-values.mjs)).
- If every share is paid out before the resolution, nobody is left for the buffer, and it can go to the treasury through `RecoverOrphan`. `lastShares` suggests keeping some shares and blocks nothing. While they exist the pool takes joiners who pass the deposit checks, at a price that includes the buffer.
- Anyone can call `RecoverOrphan` once the market is resolved or gone and no share, waiting request or owed amount is left. It credits positive available capital to the treasury, to be paid by `ClaimFees`. Any remaining unpaid gain is first claimed at Core's resolution payout ratio. The pool's four fifths of unsettled fees are included. ([source](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpSettle.lean)).
- A share that nobody redeems, also one sent to the share escrow as a gift, keeps the pool from being empty. While the market runs, an open position keeps shares in it only while the pool has equity (at zero equity an accepted payment of nothing can burn them all, and holders can burn share tokens outside the program). With a share left, the offer gets no new curve until the market is resolved or a later release supersedes it; other offers of the coin are free ([A new curve](../protocol/generations/g0004/README.md#a-new-curve-after-an-emptied-pool)).
- Anyone can reset an open curve whose share supply is zero, for example after holders burned their shares. The recorded reserve goes to the curve's fee escrow, where it and the pot belong to nobody any more, the opening price path returns and the release binding is cleared ([source](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Reset.lean)). `reset_pays` proves the payment and the reserve reset. A later sweep pays reserve and pot to the treasury ([source](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Sweep.lean)).
- Buffer and pool part of an open curve are paid to no seller. They stay for the market, also when every holder leaves, and then serve the next holders. If a newer curve of the offer has taken the place of an emptied one, they belong to nobody and a sweep pays them to the treasury ([the curve's money](../protocol/generations/g0004/README.md#the-curves-money)).
- A buyer on the curve pays an entry on top of amount and fee: the new shares' part of the pot. For an amount of `net` base units it is at most `ceil(net / 5)`, a fifth rounded up, so a purchase of one base unit can pay one more as its entry (`th27_entry_bound`). It changes with every trade, so the signed maximum covers it. A sale of exactly the newly minted shares, with no step in between, returns at most what the purchase cost (`th27_round_trip`). Nothing is said for other sequences, for example with burns outside the curve in between. Both are statements about the model.

**Trading**

- A fill that adds to the pool's position is taken only at a mark of its own slot, checked against a publication of at most 60 seconds (Pyth: 120) and, for a pool, a look of that slot; an addition is priced at the worst of three recorded prices: the mark, the follower and that look, and the price widens up to the band by the highest or lowest look of the last 32 to 64 slots ([additions](../protocol/generations/g0004/sources/matcher/README.md#additions-only-at-the-current-mark)). A fill that reduces the pool is quoted on a mark up to 9,000 slots old ([`old_price`](../protocol/generations/g0004/harness/tests/old_price.rs)), and on a pool price on the worse of the mark and the last look as [the matcher's rule](../protocol/generations/g0004/sources/matcher/README.md#reducing-fills-and-the-last-look) says, with its three limits. A price known before the mark reaches it can still be traded on ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- **A close can add.** If the pool holds nothing on the other side of a trader, their close is priced like an opening and needs a current price. Without one it waits, at the latest until the market ends, which anyone may start 9,001 slots after the last mark; every crank restarts that wait.
- **A close is paid from money the trader has.** What its price lies beyond the mark is taken from the free money and the margin that the close frees; unpaid gains do not count. A close that takes more is refused (Core error 108): the trader can pay in collateral first, close a smaller part, or wait until the price is nearer the mark ([`TradeFill.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeFill.lean)).
- **A position that cannot bear its loss cannot be traded.** A trade is refused when the loss since the last settlement is more than the position's unpaid gain, its margin and the free money cover (Core error 107): the trader can pay in collateral that covers it and then close; otherwise anyone may liquidate it, while a debt remains and the market's mark is recent enough or the market is in wind-down ([`PortfolioWalk.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/PortfolioWalk.lean)); with the debt covered and no liquidation, the close is still bound by the point above.
- **A pool price that cannot be expressed gives no look.** A price below or above what the price program can write down is refused (error 1009): the trader can send the close without a look, and from the 151st slot after the last recorded look it is priced at most the half-spread from the stored mark, rounded up to a tick, and at an old price exactly at it ([limit](../protocol/generations/g0004/sources/matcher/README.md#reducing-fills-and-the-last-look)); a close that would add to the pool's position waits for a price or for the end of the market.
- **Whoever looks decides what a pool price shows.** The price program sees only the looks it is sent ([limit](../protocol/generations/g0004/sources/price/README.md#a-limit-who-looked)). A thin pool can be moved by whoever pays for it, and whoever opened the curve may own the pool: who deposits into the pool of shares of such a market can lose all of it. A price account asks no least depth of its pools ([least depth](../protocol/generations/g0004/sources/price/README.md#the-least-depth)).
- **Liquidation on an old mark.** In a running market, a takeover needs a nonzero mark at most 9,000 slots old in the market concerned. Core refuses it on an older one. Up to that age it uses that mark, also if the price has moved since. During wind-down, positions are settled against the frozen market, and resolution needs them all cleared ([`Takeover.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/Takeover.lean), [`TakeoverProgram.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TakeoverProgram.lean), [`Portfolio.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/Portfolio.lean), [`Resolve.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/Resolve.lean)).
- A reduce-only close can add to the pool's position. The matcher then quotes what an opening gets: the room left under the market's ceiling, at a steep price beyond the pool's capacity at the current mark. Like an opening, it is refused at an old price, without a check of the mark in the same slot, or where the price does not fit the band. Core asks the pool for the initial margin; a pool that cannot post it takes a part or nothing ([matcher limits](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- The matcher's other limits: its bounds hold per quote and not for the position over time; its working values are not calibrated ([matcher](../protocol/generations/g0004/sources/matcher/README.md#limits)).
- Two accounts that trade against each other can fill Core's market ceiling. Opening directly against each other at the mark, each pays an opening fee into the market's reward pot and must keep margin as the mark moves, even with zero funding ([`TradeMoney.lean`](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeMoney.lean)). While the ceiling is full, Core refuses fills that add contracts. Transfers of existing exposure can still succeed. The test shows the refusal and a transfer, not the cost of holding the ceiling ([graduation](../protocol/generations/g0004/README.md#graduation-in-two-steps), [test](../protocol/generations/g0004/harness/tests/graduation/limits.rs)).
- One portfolio assertion does not bind the filled quantity. Two around a trade, with the position checks selected, bind it except where Core's rounding hides a difference on a cut side. They give no fill price and do not state that Core changes nothing else ([assertions](../protocol/generations/g0004/README.md#a-trade-bound-to-a-portfolio)).

**Market start**

- A stranger's payment into a market's insurance pot, which has no key, keeps the market from being closed, and with it the rent of its reservation (`closes_iff_empty`).
- An unused reservation can lose its rent. Until its market is resolved, anybody can pay into its buffer or insurance, and one atom is enough for Core to refuse the close. That the rent, the market's number and the money then stay for good is read from the sources, not proved. No money of a curve or a pool is in it, and the pool can start with another number ([Still open](../protocol/generations/g0004/README.md#proved)).

**Frozen accounts**

- A frozen account can neither send nor receive. A frozen vault blocks graduation and any operation that needs a nonzero transfer through it, such as payments into and out of Core and fee settlement. Trades and some requests go on. A frozen treasury account blocks payments into it; another usable account of the treasury can be named. A request can leave delivery owed when its destination fails the usability check and execution otherwise succeeds. A required transfer that fails rolls back the instruction. `RedeemResolved` requires a usable destination. Where you name the destination, another usable account serves ([what `frozen.rs` finds](../protocol/generations/g0004/README.md#suites-for-the-wait-the-freeze-and-the-deposit)).

**Client**

- A node can restrict listing accounts, or leave accounts out without saying so ([exits](../protocol/generations/g0004/README.md#getting-out-with-a-key-and-a-public-node)).
- While a market runs and the pool cannot pay its loss, the client reads only the pool's portfolio: it does not see whether a trader's portfolio needs liquidation ([pool shares](../protocol/generations/g0004/README.md#the-pools-shares)). In wind-down or after the resolution it also looks through the other portfolios the node lists ([blockers](../protocol/generations/g0004/client/blockers.mjs)).

### Who keeps which rights

No program of this version is deployed, so there is no live authority to check.

| Who | Right |
| --- | --- |
| Bootstrap key | Once: sets the first operator and the notice, at most one day ([source](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Governance.lean)). The notice is not changed later. Its smallest value is compiled into the build; the draft build allows zero |
| Register operator | Has no say in the terms of curves. Proposes, cancels and, after the notice, activates releases. Nominates a successor, or cancels that; the successor signs before the expiry, which cancels a pending release ([governance](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Governance.lean), [releases](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Release.lean)). After an activation a curve of an older release can lose its offer's slot to a new curve of the same offer |
| Whoever opens a curve | Chooses target, curve fee, trading fee, leverage (2x or 3x), the price account and whether it is a bonding curve or a fair launch, once; the target sets the size of the market, the price account where its price comes from ([an offer](../protocol/generations/g0004/README.md#an-offer-a-coin-with-its-terms)). Nobody can change them later. The price account has to be finished at the opening, so its sources are fixed before anybody pays into the curve. Anyone can open another offer of the same coin with other terms |
| Holder of a new price account's key | Starts the account once and chooses its sources and sampling parameters; until then the address stands for no source, and no curve opens on it. Afterwards the key has no right ([price program](../protocol/generations/g0004/sources/price/README.md)) |
| Price publisher | There is none. The price program has no signer beyond a new account's own key, and nobody can change what an account reads ([price program](../protocol/generations/g0004/sources/price/README.md)). Pyth's publications come from Pyth |
| Quote token issuer | Freezes accounts, if the token has a freeze authority ([`frozen.rs`](../protocol/generations/g0004/harness/tests/frozen.rs)) |
| Treasury owner, compiled in | Is paid a fifth of the reward pot, what `RecoverOrphan` books, and what a sweep takes from a curve: a fifth of the fees beyond the buffer, donations and money without an owner. A sweep can also return the rent of closed escrows to its payer. Anyone can send `ClaimFees` and a sweep ([fees](../protocol/generations/g0004/sources/wrapper/PerpUpG0004/Wrapper/LpFees.lean), [sweep](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Sweep.lean)) |
| Nobody | The matcher has no owner, update or pause ([matcher](../protocol/generations/g0004/sources/matcher/README.md#instructions)); the pool has no pause ([pool shares](../protocol/generations/g0004/README.md#the-pools-shares)) |

The terms of a curve, the release binding of a curve with holders, and existing pool and market bindings stay fixed ([`Open`](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Open.lean), [`Trade`](../protocol/generations/g0004/sources/curve/PerpUpG0004/Curve/Trade.lean), `th6_bindings_never_change`). Prices, balances and market status can still change in operation.

The Register accepts a release only if its Wrapper, Verifier, price program and listed components are programs without upgrade authority. This check does not cover the Register and the Curve themselves ([source](../protocol/generations/g0004/sources/register/PerpUpG0004/Register/Release.lean)).

## Generation 3

What the Generation 3 programs do not cover, and whom you rely on. Devnet with test USDC. No program has an upgrade authority.

| Limit | What it means |
| --- | --- |
| Trading limit and short-term deposits | Short-term deposits can raise trading limits and leave remaining LPs carrying more price risk. |
| Locked shares | Part of a withdrawal can stay locked until the pool can settle it. There is no deadline. |
| Burning shares | If all shares of a filling curve are burned outside the Curve program, anyone can move the remaining reserve into the curve’s fee account. |
| Empty pools | Once a pool has no shares left, including locked shares, it cannot accept new deposits in this version. |
| Cancelling a request | Cancellation depends on price availability and market status. Owners can cancel any pending request after 411,429 slots. See “When can you not cancel?” in the [Wrapper README](../protocol/generations/g0003/sources/wrapper/README.md). |
| Price publisher | One key signs both price reports on Devnet. FEED checks signature, age and agreement. It cannot know whether the publisher read the market correctly. |
| Trades and the age of a price | Priced requests and market openings accept timestamps from 60 seconds behind to 30 seconds ahead. Trades can use older prices. |
| Trading costs | The trading charge and the price spread are set in the programs. No theorem bounds them. |
| Register operator | The operator sets new curve terms, proposes, cancels and activates releases after the stored notice, which is zero seconds on Devnet, recommends markets and nominates a successor. |
| Quote token | Circle can freeze accounts of Devnet USDC. A transfer from or to a frozen account fails. |
| Proofs | They cover Lean functions and models. The compiler, the Solana runtime and the Token program are assumed to work as specified. |
| Review | AI-assisted review, no external audit. |

## Generation 1

Use only test funds. The five program upgrades are disabled. The single publisher still selects and signs both observations. A faulty or compromised publisher can misprice a market. The keeper must maintain each market inside its 2,667-slot window. A lapse can lead to permanent wind-down.

Depositing or redeeming just before a price update can shift gains or losses between LPs. A tiny open position can delay locked payouts. Even a small balance can keep a curve in its tier. Rent calculations assume a threshold of 1.0 or 2.0. Review the [G1 specification](../protocol/generations/g0001/SPEC.md) before relying on any particular exit.

The following sections describe the earlier experimental generation.

## Summary

| Component | Trusted for | If it fails |
| --- | --- | --- |
| PerpUp programs (Launch, FEED, fee splitter) | Correct custody and accounting | No upgrade path. A fix is a new generation; exits of the old one stay callable |
| Percolator Lean programs | Margin, liquidation, vault accounting, wind-down | Same: immutable, upstream's behaviour including any defect |
| Price publisher (one key) | Honest, live prices | False prices can migrate a curve or move a mark; a stopped publisher halts migration and marks, and markets can then be wound down |
| Quote token issuer | Not freezing protocol accounts | Transfers involving a frozen account fail; no program-level remedy |
| lean-svm compiler | Translating source to bytecode faithfully | Proved source properties may not hold for the executable |
| Solana runtime and cluster | Execution, Ed25519 precompile, sysvars, liveness | Out of scope of any program |

## What needs no trust

- **Immutability.** None of the programs has an upgrade authority. The three PerpUp programs have no administrator, pause or parameter instruction; Launch configures each market's Percolator accounts once, at graduation, as the curve's PDA. [VERIFY.md](VERIFY.md) shows how to check the deployed bytes and the missing authority.
- **Permissionless operation.** Open, Buy, Sell, Reopen, the fee splitter Crank, StartWindDown, ClearDeadLeg, ResolveMarket, ClaimResolved and Claim need no PerpUp key. The [client](../client/README.md) sends each of them from any wallet through any RPC endpoint.
- **Fixed destinations.** Every transfer in the three PerpUp programs goes to an account the code checks: curve fees and the treasury share to a token account of the compiled treasury owner, LP capital into the vault portfolio of the curve's own vault. Sell and Claim require the signer's authority to burn the shares; the quote destination is chosen by the caller, and the client uses the signer's associated token account. This is established by review and by tests that substitute accounts and observe the refusal. It is not proved: Graduate's CPI chain and the account bindings are outside the proofs ([PROOFS.md](PROOFS.md)).
- **The treasury cannot block exits.** The programs accept any plain quote token account owned by the treasury owner, and anyone can create one. Closing a treasury account does not stop buys, sales, cranks or claims.

## Price publisher

A Devnet program cannot read Mainnet accounts. Prices are Mainnet pool observations signed by one key, compiled into FEED and operated by PerpUp.

FEED enforces:

- a record holds exactly what that key signed for this cluster, this program, this mint, Mainnet USDC as quote and a registered venue;
- the observation is fresh and newer than the stored one, with confidence within 5 % of price;
- a market feed is built from two such records of different venues and pools that agree within 1 %.

FEED cannot enforce that the publisher read the pool honestly, that the pool is the one named, that the price is not inverted, or that the two pools are economically independent. "Two venues" means two pools on two DEX programs, observed and signed by one party.

| Failure | Effect | Recovery |
| --- | --- | --- |
| Key signs false prices | A curve can migrate at a false price. A market's mark can move by at most 0.75 % per update, which can trigger liquidations | None in the affected generation |
| Publisher stops | No curve migrates. Markets receive no marks | Frozen curves reopen after 600 s and holders sell ([EXITS.md](EXITS.md) A). After 2,667 slots anyone winds a market down and LPs claim (EXITS.md B) |

The publisher's selection, validation, aggregation and signing policy is in [`publisher/`](../protocol/generations/curve-first-1/publisher/README.md). Publishing the code does not prove that the operator runs it. The admission rule (two venues, 15,000 USD of depth) is publisher policy, not a program rule.

## Quote token

The quote token is Circle's Devnet USDC, which has a freeze authority. The DEX is initialised with `allowFreeze = 1`. The SPL Token program refuses every transfer from or to a frozen account:

| Frozen account | Blocked |
| --- | --- |
| DEX vault | Deposits, withdrawals, claims and wind-down payouts of every market |
| Curve escrow | Buy, Sell and Graduate of that curve |
| Treasury token account | Buy, Sell, Crank and Claim using it; another account of the treasury owner works unless frozen too |
| Holder account | That holder's claim into it |

This table is derived from the source and has not been exercised.

## Proofs and compiler

Each Lean proof states a property of a model, of a source definition or of the program source under lean-svm's semantics ([PROOFS.md](PROOFS.md) names the level). Nothing is proved about the executables. The lean-svm compiler is not verified; `--certify` is upstream's lowering certification, not a proof about a given executable. What can be checked independently is that the source builds to the deployed bytes ([VERIFY.md](VERIFY.md)). Scope and exclusions: [PROOFS.md](PROOFS.md).

## Upstream programs

Core, Vault, Matcher and Oracle Adapter are Percolator Lean at the pinned commit, unmodified. Their executables equal upstream's certified digests and the release build replays upstream's proofs. Margin, liquidation, wind-down, resolution and vault accounting are upstream's behaviour.

## Known limits

- **Claims are limited by open positions.** While the vault portfolio holds a position, five times its initial margin stays in the vault, in an active market a claim needs a market feed at most 60 s old, and the client does not build that claim ([SPECIFICATION.md](SPECIFICATION.md) §8, [EXITS.md](EXITS.md) C).
- **Fee capture before a crank.** A vault deposit placed just before a crank receives part of the fees accrued earlier (§8).
- **Slot-based staleness.** 2,667 slots are about ten minutes at 225 ms per slot and longer at slower slots.
- **Liquidation on an old mark.** Until wind-down starts, Core may liquidate on a mark up to 2,667 slots old.
- **No external audit.** They have had an AI-assisted security review only. The programs are deployed on Devnet only; a Devnet reset removes them.
