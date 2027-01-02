<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Matcher

The program that quotes prices for the pool's portfolio in Core's trade with a matcher (Op 23). One account per pool,
no state besides settings written once, what `CheckMark` records of the looks and the price window. **In development, not deployed.**

## Instructions

| Instruction | Accounts | What it does |
| --- | --- | --- |
| `Init` (op 0) | context (writable, signer, fresh, 232 bytes) | The seven data bytes behind the op are zero. Writes the pool's portfolio, its market's Adapter state, market number, depth risk `D`, half-spread `h`, slope `k`, slope above the capacity `s`, `maxOi` and the capacity at this time `C0` (not 0). No instruction changes them. |
| `Quote` (op 2, sent by Core) | context (writable), the pool's portfolio, a third account that Core passes (the instructions sysvar) and the program does not read | Answers one row. Writes the first 32 bytes of the context, calls nothing. |
| `CheckMark` (op 3) | context (writable), the pool's portfolio, its market, its Adapter state, the price account that the Adapter reads | Anyone. Records the slot and the mark in the context if the mark stands on the price record now; else records 0 and 0 for them. Either way it records the price and the slot of the pool's last look, the follower `M` (all 0 for Pyth) and what a Pyth price adds to the half-spread. |

There is no owner, update or pause.

## Additions only at the current mark

A fill that adds to the pool's position is quoted only after a `CheckMark` of the same slot whose mark is the row's
(error 1701). What a fill that reduces the pool reads of the check is [the last look](#reducing-fills-and-the-last-look)
alone. Core still asks that the
market's mark is young enough for any trade, and anyone can bring it there with the price program's instruction, the
Adapter's record and its crank.

`CheckMark` records only if all of these hold: the market cranked in this slot and its mark is the Adapter's base price;
that price was published at most 60 seconds ago, 120 for Pyth (at most 30 ahead); for a pool source, the price account
was looked at in this slot and it is settled, or it has 8 samples since the last silence. It never fails for the state
of the price. A packet that adds is: the price program's look or reading of Pyth, the Adapter's record, its crank,
`CheckMark`, the trade.

**An addition is priced at the worst of three recorded prices**, for the taker: the market's mark, the follower `M`
of the price record and the price of the look of this slot. A buy takes the highest, a sale the lowest. The half-spread
of an addition is `h` plus the distance from the mark to that price, in basis points of the mark, rounded up
(`Policy.additionSpread`, `Policy.worst`). A Pyth record has no `M` and no looks; in their place its half-spread has
what `h` lacks to 50 basis points (`Policy.PYTH_ADDING_HALF_SPREAD_BPS`), because the publication may be two minutes old.
Above Core's band the addition is refused. A recorded number above the highest price counts as none.

**A window of looks widens further, without refusing.** `CheckMark` keeps the highest and lowest look that it recorded in
the present bucket of 32 slots and in the one before (`Policy.keep`). A buy that adds also counts the highest of them, a
sale the lowest (`Policy.counted`): the half-spread of the price line grows with it, up to Core's band and no further,
and where the band reaches past the highest price or past a price of 1 it does not count. It causes no refusal: whether the
price of an addition fits is decided by the mark, `M` and the look of the slot alone, so a look of this slot can refuse
where the same price, kept in the window from an earlier slot, only widens. A bucket that is older than the one before counts for nothing,
and so does the window of a context without a recorded look. A look that was far off therefore makes additions on one side
dearer for 32 to 64 slots, and a fill whose limit does not allow for that waits or is refused by Core. The window is as
current as the checks: a price that no `CheckMark` recorded is not in it.

**The check is about the observation that it read.** `M` and the look are those before `CheckMark`. A later look in
the same slot changes nothing for that check, also if the pool has moved; the next `CheckMark` takes the new look, and in
the next slot the old check is worth nothing. Whoever wants the pool's state of the moment sends look, check and trade in
one transaction.

## Reducing fills and the last look

`CheckMark` records the price of the pool's last look and that look's own slot (context bytes 88 and 96), whether or not
it accepts the mark. A fill that reduces the pool, at a price that is not old:

| The recorded look | The fill |
| --- | --- |
| of this slot | priced at the worse, for the taker, of the mark and the look, the half-spread from there, within Core's band |
| 1 to 150 slots before (`Policy.LOOK_WAIT_SLOTS`) | refused, error 1702 |
| older, or none (also every Pyth market) | priced at most the half-spread from the mark, rounded up to a tick |

At an old price, which every row of a wind-down carries, it is filled at the mark and no look is asked. A packet that
closes on a pool price is: the price program's look, the Adapter's record, its crank, `CheckMark`, the trade. The taker's
signed price limit binds as before. Fresh looks by others can prolong the wait only as long as a look can be recorded,
and then the closer can carry one too.

Three limits:

1. Where no `CheckMark` lands, a close is priced without a look from the 151st slot after the last recorded one: at most
   the half-spread from the mark, rounded up to a tick, and exactly at the mark at an old price.
2. A pool that no look can read for a while, because its venue pauses it, a vault is frozen or its own rule for a look is
   not met, holds back closes on that market for 150 slots after the last look. Where others can bring about such a state
   again and again, they stay held back. A trade that both sides sign (op 11) does not ask the matcher.
3. A price account asks no least depth: a pool with very little left keeps moving the mark, by at most its cap a sample.

## The rule (`PerpUpG0004/Matcher/Policy.lean`)

`E` is the pool's booked money (capital plus locked margin) as Core settled it before asking. `n` is the pool's position
from the request. The capacity is `C = floor(min(E, D) / 15 / mark)` contracts. All distances are from the mark, against
the taker; the average of a fill is rounded outward to a price tick once.

| Fill | Quantity | Distance |
| --- | --- | --- |
| Reduces the pool's position | up to `n` | `h`, and with a look of the slot also what that look lies on the taker's side of the mark, within the band; after a look 1 to 150 slots old none |
| Adds to the pool's position or starts one, also when the taker closes; after `CheckMark` | up to `maxOi - |n|` | the average of the line below over the contracts filled, with the half-spread of an addition for `h` |
| At an old price or in wind-down | only fills that reduce the pool | none: exactly the mark |

The line at position `x`: `h + k * x / K` up to the knee `K`, then `h + k + s * (x - K) / max(K, C0)`, and never more than
Core's band (`imBps - mmBps`). The limit and the knee stand in one definition, `Policy.reach`: the limit is
`maxOi` and the knee is `K = min(C, maxOi)`. `maxOi` is the market's ceiling per side, so the pool is quoted into every
position that the market can hold. Money moves only the knee: more of it or a lower mark raise `C` and with it the
gently priced part; with little money the steep line starts early, and with `C = 0` at the first contract. With the
working values and `maxOi = 2 C0` at `K = C0`, the lower half of the room costs 31.5 basis points on average, the upper
half 433 and the whole room 232.25, before rounding to a tick. One fill never takes the pool through flat.

**Nobody is asked who they are.** Price, quantity and refusal depend on the row, the pool's money and the settings, and
for an addition on the check of the slot. An
opening, a close, a plain key, a wallet that is a program and a call through another program get the same answer to the
same row. "Only reduce" is held by Core alone, behind the quote.

**An order fits whole or not at all.** The matcher cuts a quote to its own room, but Core refuses the whole order if the
quote passes the market's ceiling (114) or the order's price limit (`InvalidArgument`). `largestFill` in the client
sizes an order to both, and `openingRoom` shows room and price for a direction.

**The limit is the taker's own bound.** A fill that lands first moves the price, up to the end of the steep half, for an
opening as for a close. Take the limit from the price you were shown, plus what you accept, and give it to `largestFill` too.

**Where the price does not fit.** A fill that adds to the pool is quoted only if the line's whole distance, at least `h`,
is a price from 1 to Core's highest and inside the band. It is never quoted at a cut-off price: the matcher refuses it
(`execPriceClamp`). That happens at marks near the highest price for a buying taker, and where the band is less than `h`
or less than a price tick (below a mark of 6 at a band of 1,667 basis points). Fills that reduce the pool stay quoted, at
the cut-off price.

Working values for `Init`: `h = 30`, `k = 3`, `s = 800` basis points; `C0` is the capacity at that time and `maxOi` the
market's ceiling. The three working values are not calibrated, and the program does not read them.

With these values a fill that reduces the pool pays 30 basis points, on a pool price and on Pyth alike. A fill that adds
pays at least 30 basis points on a pool price and at least 50 on Pyth, and on a pool price it pays at least 30 beyond each
of the three recorded prices.

## A quote is not a fill

Core executes a quoted fill only if the pool can fund what it takes over, and only within the market's ceiling. A fill
that reduces the pool needs no margin. A fill that adds needs initial margin on the pool's whole position. The quote does
not look at whether the pool has it, so Core can refuse a quoted fill: a pool whose money has left or fallen takes only
what it can still margin. `poolCanFund` in the client estimates it before signing, for a pool refreshed
in this market. It leaves out the rounding of a side that was cut, additional margin and the pool's other positions.

## Limits

- **Where the price is cut off, the pool is paid less than `h` for a fill that reduces it,** at the worst nothing. Core
  charges the pool no trading fee on such a fill.
- **The limit is not a measure of the pool's money.** A quote that adds leaves the pool with at most `maxOi` contracts,
  also when that is far more than `C`. A move against a large position of a small pool can use up its money.
- **A close can be refused or filled in part.** A close that adds to the pool has the price of an opening, and Core asks
  the pool for its initial margin. It is refused where the pool cannot post it, and at the marks where an opening is
  refused. The trader then takes a smaller amount, needs another counterparty, waits for the pool's position to shrink or
  for more money in the pool. A fill that reduces the pool needs none of this.
- **A price that is known before the mark reaches it can be traded on.** The pool loses at most its position times the
  move. The half-spread stands against it, an addition is priced from `M` and the look too, and Core moves the mark by at
  most 75 basis points a step. Before fees, a fill that opens costs at least 50 basis points on Pyth and one that reduces
  30; on a pool price each costs at least 30, and the opening also the distance to the worst recorded price, which does not
  show a move of the pool's source since the last look.
  After a pause of the price updates additions wait for a publication of at most 60 seconds (Pyth: 120), and after a
  silence of a pool source also for 8 samples. Fills that reduce the pool are quoted on the last mark until it is older
  than the market's staleness limit, 9,000 slots, and follow [the last look](#reducing-fills-and-the-last-look).
- **Splitting can save a little.** At one mark and knee, two fills save less than a price tick per contract (proved) and
  can pay more than one, as each is rounded up. In real trades the spread of a fill is booked before the next is quoted.
  While `C` is below `maxOi` this moves the knee, and later pieces are a little cheaper: with the working values by at
  most 0.54 percent of what was paid, plus rounding, as long as nothing but the splitter's own spread changes the pool's
  money. Outside that the bound does not apply: gains that become payable between two pieces raise the capacity too, and on
  a side that was cut the pieces do not end at the same position as one fill. From a capacity of `maxOi` on the knee
  stands still. Closing 200 contracts into a flat pool with a capacity of 100 pays 4.645 in one fill and 4.63029 in 100
  pieces; closing 10 at a capacity of 5, a twentieth of `C0`, pays 0.04225 in one fill and 0.0422475 in 100.
- **The band is counted in whole basis points of the mark,** which at a very small mark is narrower than Core's.

## What replaces the protections of the released matcher

| Released | Here |
| --- | --- |
| Pause and exit cooldown, requested by the pool's owner | Nothing to request. Fills that reduce the pool are quoted unless they [wait for a look](#reducing-fills-and-the-last-look); a market that winds down takes no openings. |
| Adaptive price (confidence, volatility, flow and impact terms) | A fixed half-spread and a price line in the position. At an old price nothing opens. Price confidence is checked where the oracle accepts a price. |
| Capacity stored and refreshed from measured depth and equity | Read from the pool's money at every quote; only the depth risk is fixed at `Init`. |
| Per-fill limit | None. The price is the average of the line from where the position starts to where it ends. |

## Promises

What a user can rely on, and on what it rests. "Rule" and "call" are explained under [Proofs](#proofs-proofs); tests run the
compiled programs in both runtime profiles and are in `harness/tests/matcher/`. The code is `Program.lean` and `Policy.lean`
in `PerpUpG0004/Matcher/`.

| Id | Promise | Assumes | Implementation | Evidence | Open |
| --- | --- | --- | --- | --- | --- |
| M1 Same request, same answer | A key, a program, an opening and a close get the same price, quantity or refusal for the same row at the same pool; for a fill that adds, also in the same slot and after the same `CheckMark`; for one that reduces, with the same look. Core alone holds "only reduce". | A1, A2, A3, A5 | `quoteHandler`, `Policy.quote` | `caller_is_no_input`, `answer_is_the_rule`, `answer_depends_only_on_row_money_settings_check`, `accepted_quotes_agree` (call); `wallet.rs`, `settlement.rs`, `cases.rs` | That whole trades end the same is tested, not proved |
| M2 Exit | A fill that reduces the pool is quoted at any price age and any capacity, at most the half-spread from the mark, rounded up to a tick, and from the look of its slot where that is worse, and at an old price exactly at the mark; it waits only 1 to 150 slots after a look. | A3, A4 | `Policy.quote` | `reduce_always_quoted`, `unlooked_refused`, `silent_pays_mark` (rule); `exits.rs::reducing_fills_are_always_quoted`, `a_reducing_fill_takes_the_look_of_its_slot` | For accepted calls tested, not proved |
| M3 Price | No quote is better for the taker than the mark or outside Core's band, and one that adds to the pool pays at least the half-spread beyond the worst of the mark, `M` and the look of its slot. | A3, A4 | `Policy.curve`, `Policy.quote`, `Policy.worst` | `mark_or_better`, `adding_carries_half_spread`, `adding_worst_of`, `quote_cases` (rule); `adding.rs`, `cases.rs`, `limits.rs::the_last_marks_at_which_an_opening_is_quoted` | The working values are not calibrated |
| M4 Size | One quote that adds leaves the pool within `maxOi`, the market's ceiling, whatever its money and the mark have become; the steep part starts at `min(C, maxOi)`. | A3, A4 | `Policy.reach` | `quote_size_bound` (rule), `close_has_room` (rule, with Core's records); `limits.rs::openings_add_up_to_the_limit_only`, `the_steep_part_starts_at_the_capacity` | Per quote, not over a history of trades |
| M5 Reach of the price | At every price that the price program can publish, from its lowest, the whole room is quoted if the half-spread of the addition fits Core's band, up to where a buyer's price would pass Core's highest; a fill that adds is quoted only after a `CheckMark` of its slot at that mark. | A3 | `Policy.ceilingTicks`, `Policy.quote` | `adding_quote_vouched`, `check_records` (call); `limits.rs::the_whole_room_is_quoted_at_the_lowest_published_price`, `the_last_marks_at_which_an_opening_is_quoted` | The reach is tested at the edges with the working values and the harness's band, not proved |
| M6 Custody | The matcher holds no money and moves none: a call changes only the data of its own account and calls no program. | A5 | `quoteHandler` | `direct_call_writes_only_context` (call) | None known |
| M7 No owner | Nobody can change a pool's settings, pause it or replace the rule after `Init`. | A5, A6 | `initHandler`, `rows` | `init_accepted`, `settings_stay`, `check_records` (call); `settings_from_init` (history); `limits.rs::init_writes_once` | None known |

| Id | Assumption | Where |
| --- | --- | --- |
| A1 | Core fills an order that says "only reduce" for no more than the taker has on the other side. | [`TradeWithMatcher.lean`, line 179](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeWithMatcher.lean#L179) |
| A2 | Core reads one order of 18 bytes per passed market, from byte 1. | [lines 49-63 and 95-103](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeWithMatcher.lean#L49-L103) |
| A3 | Core asks once, only when the pool's records are up to date in the passed markets, and the row holds the market's mark and band and the pool's position. | [lines 109-111 and 131-140](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeWithMatcher.lean#L109-L140) |
| A4 | Core takes an answer only under the number it asked with, for no more than was asked and no worse than the order's limit. | [lines 160-165 and 174-179](https://github.com/aeyakovenko/percolator-lean/blob/be0d1cf19944400a5a65f2b4c35a42710aba029c/Percolator/Core/Impl/TradeWithMatcher.lean#L160-L179) |
| A5 | Only an account's owner program writes it, and a failed transaction changes nothing in it. | [What is assumed](../../../../../docs/TRUST.md#what-is-assumed-for-it) |
| A6 | The compiler translates the source faithfully, and the released program is the built one without upgrade authority. | [Proofs and compiler](../../../../../docs/TRUST.md#proofs-and-compiler) |

## Proofs (`proofs/`)

No `sorry`, no own axioms. "Rule" statements are about `Policy.quote` for every setting that `Init` accepts; "call"
statements about the program's handler or accepted calls of its entry point in Lean. The build requires `lean-svm --certify` to pass.
Neither that check nor these theorems prove the compiled binary.

| Theorem | About | Statement |
| --- | --- | --- |
| `quote_refuses_only_age_check_room_or_price`, `cut_off_refused`, `quote_cases` | rule | Every row with a mark, band and quantity is quoted, or refused for an old price, an addition without a check, a reducing fill that waits for a look, nothing left, or an adding fill whose price does not fit; the price is the line's exact average, rounded once. |
| `adding_quote_vouched`, `accepted_adding_is_checked` | call | For an accepted quote that adds, the context names this slot and the row's mark as checked. If the state was reached from the program's deployment, an earlier `CheckMark` for this context in the same slot recorded them: the row's mark is the mark of the pool's market, taken in this slot from the Adapter's price, which was young; a pool's price account was looked at in this slot and is settled or warm. |
| `check_records`, `check_vouched` | call | `CheckMark` takes the context's portfolio, market and Adapter state and the price account that this state names. It writes the clock's slot and that market's mark if all conditions hold, else 0 and 0, and the Pyth addition (at most 50), the last look, `M` and the window moved on by that look; nothing else. No other instruction names a checked mark, over any history. |
| `answer_is_the_rule`, `answer_depends_only_on_row_money_settings_check` | call | Once the request's form and accounts pass, the answer or the error is the rule's, of the row, the pool's money, the settings, the recorded look and what counts of the window and, for a fill that adds, whether its mark was checked in its slot, the recorded Pyth addition and `M`. Two requests that agree in these get the same. |
| `reducing_needs_no_check` | rule | A fill that reduces the pool gets the same answer whatever the context says about an accepted mark: only the recorded look enters. |
| `reducing_worse_of` | rule | A quoted fill that reduces the pool at a price that is not old lies from the mark by the half-spread and, with a look of its slot, that look on the taker's side, within Core's band. |
| `unlooked_refused` | rule | At a price that is not old, a reducing fill without a look of its slot is refused (1702) while the last recorded look is recent. |
| `silent_pays_mark` | rule | With no look recorded, or an older one, a reducing fill is quoted at most `h` from the mark, rounded up to a tick, and at an old price exactly at the mark. |
| `caller_is_no_input`, `quote_runs_as_decided` | call | With the same request to the same two accounts of the pool in the same slot the program decides the same, refusals before the rule included, whoever signs and whatever the third account and those behind it hold; and a run whose accounts are parsed ends with that decision. |
| `accepted_quotes_agree` | call | Two accepted quotes with the same row, settings, money and look, and for a fill that adds the same Pyth addition and `M`, show the same price and quantity in the context. |
| `window_only_widens` | rule | With the window the same row is refused with the same error or quoted for the same quantity, at the same price or a worse one for the taker than without it. |
| `holding_after`, `counted_after`, `highest_spec`, `lowest_spec` | rule | After any successive checks of looks that have a slot and come in its order, what counts are exactly the highest and lowest recorded price of the looks of the present bucket and of the one before; older ones are gone. |
| `checks_counted`, `looks_ordered`, `has_checks` | call | The same over any history of this program, the price program and the Adapter, with any other instructions in between and without assuming the order: the checks of a context since its `Init` read one price account, and the slots of the looks that they found never go back. What counts of the window are the highest and lowest recorded price of those looks that have a slot, in the present bucket and the one before. Every context in such a history has this list of checks. Assumed: the history starts at a fresh deployment of the programs, slots stay below 2^48, and at the first check the context's Adapter account is funded, belongs to the Adapter program, has its size and marker and names a feed of the price program. |
| `adding_exact_price` | rule | A quoted fill that adds lies from the mark, against the taker, by exactly the line's average from the half-spread with the window. |
| `keep_high`, `keep_low`, `kept_counts`, `silent_window` | rule | A kept look is within the window's highest and lowest in its own bucket and the next; outside these, or without a recorded look, nothing counts. |
| `adding_carries_half_spread`, `adding_worst_of` | rule | Every quoted fill that adds is at least the half-spread of an addition from the mark, rounded up to a tick, against the taker: at least `h` and the Pyth addition beyond the worst of the mark, `M` and the look of its slot. |
| `gap_only_widens` | rule | With a follower or Pyth addition that gives a narrower half-spread the same row is quoted for the same quantity at the same price or a better one for the taker. |
| `quote_good_answer` | call | After an accepted quote, for settings that `Init` accepts, a Pyth addition below 2^63 and a context with its mark, the context holds an answer in the form and ranges of Core's `MatcherRequest.GoodAnswer`. |
| `mark_or_better` | rule | A quoted price is never better than the mark for the taker, inside the band, the mark itself at an old price. |
| `quote_size_bound` | rule | One quote: a reducing fill does not pass flat; any other ends at `maxOi` or before. |
| `fitting_is_quoted_whole`, `close_has_room` | rule | A fill that ends within `maxOi` is not refused or cut for its quantity. With the market's ceiling as `maxOi`, in a market within its ceiling whose records are sound, no close by another portfolio is refused for its quantity: one that adds to the pool is such a fill, and one that reduces the pool is quoted up to what the pool holds. |
| `same_side_within`, `close_opens_nothing` | Core's records | Two portfolios hold on one side at most what the market counts there, also after a cut. A close opens nothing, so Core does not ask its ceiling. |
| `split_saves_under_a_tick` | rule | At one mark, knee and recorded prices, the one fill is dearer than two adding fills by less than a tick per contract; nothing bounds how much cheaper it is. |
| `reduce_always_quoted` | rule | A fill that reduces the pool and does not wait for a look is quoted at any price age and capacity and without an accepted mark, at most `h` from the mark (rounded up to a tick) and what a look of its slot lies on the taker's side; at an old price exactly at the mark. |
| `close_quoted`, `close_finds_room` | example | The premises of `reduce_always_quoted`, `silent_pays_mark` and `close_has_room` can hold together: they are proved of one close of a trader who is long one coin against a pool that is short one, with the accounts of Core written out. Its price is old, so it is quoted exactly at the mark. That a market comes into this state is not shown. |
| `init_accepted`, `settings_stay` | call | `Init` needs a fresh, signing account and settings that fit, writes what was sent and names no checked mark; an accepted quote leaves settings and check. |
| `settings_from_init` | call | After any history of this program, the price program and the Adapter, with any other instructions in between, a context has the pool account, the market, the Adapter and the settings that the data of its `Init` named. |
| `init_order`, `quote_order` | call | **Which operation a call asks for.** The matcher's table runs `Init` for the byte 0 and `Quote` for the byte 2. Every request in Core's form begins with 2; that the Wrapper's call for a new matcher account runs the same if every call is refused whose data are empty or begin with another byte than 0 is `init_matcher_order` in the [list of this line](../../README.md). |
| `direct_call_writes_only_context` | call | Whoever calls `Quote`, only the context's data changes and no program is called. |
| `check_takes_five`, `check_context`, `quote_context` | call | An accepted `CheckMark` has exactly five accounts. Its first account, and that of an accepted quote, belongs to this program, has the length of a context and starts with its mark. |

The statements about a fill that adds take the recorded Pyth addition as smaller than 2^63 (`GapFits`): `check_records`
says that every `CheckMark` records at most 50.

None of them says that Core executes a quote, or what the pool can lose. Open: a bound on the pool's position over a history of Core's trades (the statements above are per quote, on the numbers
of the request); that a market stays within its ceiling in every history of Core, which `close_has_room` takes as a
condition; and `reduce_always_quoted` for accepted calls (it is stated for the rule; that the program's checks pass
is tested, not proved). The certificate does not include `lean-svm`'s read-bounds check, as for upstream's PropAMM.
