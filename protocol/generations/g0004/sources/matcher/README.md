<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Matcher

The program that quotes prices for the pool's portfolio in Core's trade with a matcher (Op 23). One account per pool,
no state besides settings written once. **In development, not deployed.**

## Instructions

| Instruction | Accounts | What it does |
| --- | --- | --- |
| `Init` (op 0) | context (writable, signer, fresh, 232 bytes) | Writes the pool's portfolio, market number, depth risk `D`, half-spread `h`, slope `k`, slope above the capacity `s`, `maxOi` and the capacity at this time `C0` (not 0). No instruction changes them. |
| `Quote` (op 2, sent by Core) | context (writable), the pool's portfolio, a third account that Core passes (the instructions sysvar) and the program does not read | Answers one row. Writes the first 32 bytes of the context, calls nothing. |

There is no owner, update or pause.

## The rule (`PerpUpG0004/Matcher/Policy.lean`)

`E` is the pool's booked money (capital plus locked margin) as Core settled it before asking. `n` is the pool's position
from the request. The capacity is `C = floor(min(E, D) / 15 / mark)` contracts. All distances are from the mark, against
the taker; the average of a fill is rounded outward to a price tick once.

| Fill | Quantity | Distance |
| --- | --- | --- |
| Reduces the pool's position | up to `n` | `h` |
| Adds to the pool's position or starts one, also when the taker closes | up to `min(maxOi, C) - |n|` | the average of the line below over the contracts filled |
| At an old price or in wind-down | only fills that reduce the pool | none: exactly the mark |

The line at position `x`: `h + k * x / K` up to the knee `K`, then `h + k + s * (x - K) / max(K, C0)`, and never more than
Core's band (`imBps - mmBps`). The limit and the knee stand in one definition, `Policy.reach`: the limit is
`min(maxOi, C)` and the knee is `C`. As the limit is not above the knee, no quote reaches the steep part of the line
today, and `s` and `C0` change no price. With `C = 0` nothing is added. One fill never takes the pool through flat.

**Nobody is asked who they are.** Price, quantity and refusal depend on the row, the pool's money and the settings. An
opening, a close, a plain key, a wallet that is a program and a call through another program get the same answer to the
same row. Whether a fill only reduces the taker is Core's check, behind the quote.

**Where the price does not fit.** A fill that adds to the pool is quoted only if the line's whole distance, at least `h`,
is a price from 1 to Core's highest and inside the band. It is never quoted at a cut-off price: the matcher refuses it
(`execPriceClamp`). That happens at marks near the highest price for a buying taker, and where the band is less than `h`
or less than a price tick (below a mark of 6 at a band of 1,667 basis points). Fills that reduce the pool stay quoted, at
the cut-off price.

Working values for `Init`: `h = 20`, `k = 3`, `s = 800` basis points, `C0` the capacity at that time and `maxOi` twice
that. They are not calibrated. The program does not read them.

## A quote is not a fill

Core executes a quoted fill only if the pool can fund what it takes over, and only within the market's ceiling. A fill
that reduces the pool needs no margin. A fill that adds leaves at most `min(E, D) / 15` of notional, whose margin is
a few percent of the pool's money, so funding does not stop it while the pool's money is in this one market.
`poolCanFund` in the client still estimates it before signing, for a pool refreshed in this market. It leaves out the
rounding of a side that was cut, additional margin and the pool's other positions.

## Limits

- **Where the price is cut off, the pool is paid less than `h` for a fill that reduces it,** at the worst nothing. Core
  charges the pool no trading fee on such a fill.
- **The limits hold per quote, not as an invariant.** A quote that adds leaves the pool with at most `C` contracts: a
  notional of at most a fifteenth of `min(E, D)` at the quoted mark. A position that exists can still grow past that,
  because its price rises or money leaves the pool.
- **A close can be refused or filled in part.** A close that adds to the pool has the room of an opening and no more. At a
  pool that is at its capacity on that side it gets nothing, and after a price rise the capacity is smaller: at 7.5 times
  the price of `Init`, with unchanged money, a flat pool takes over about 13 percent of `C0`. It is also refused at the
  marks where an opening is. The trader then needs another counterparty, waits for the pool's position to shrink, or
  trades when the capacity has grown. A fill that reduces the pool is not affected.
- **A price that is known before the mark reaches it can be traded on.** The pool loses at most its position times the
  move. Only the half-spread stands against it: at 20 basis points and Core steps of 75, one step pays. After a pause of
  the price updates the gap can be larger: openings are quoted on the last mark until it is older than the market's
  staleness limit, 9,000 slots, and the pool cannot price a redemption in that window.
- **Splitting can save, and can cost more.** At one mark and knee, two fills save less than a price tick per contract
  (proved) and can pay more than one, as each is rounded up. In real trades the spread of a fill is booked before the
  next is quoted, so the capacity grows and later pieces are a little cheaper. With the working values this returns at
  most a thousandth of a percent of what was paid, plus rounding, as long as nothing but the splitter's own spread
  changes the pool's money and the price is not cut off. Outside that the bound does not apply: gains that become payable
  between two pieces raise the capacity too, and on a side that was cut the pieces do not end at the same position as one
  fill. The rounding that matters is one position atom of capacity at very small capacities. Where the capacity ends a
  fill, the spread that the pieces book raises it, so pieces can take the pool a little further than one fill. Closing 100
  contracts up to a capacity of 100, one fill pays 0.215 and 100 pieces pay 0.21505. In 100 round trips of 100 contracts
  at one mark, the taker pays 41.4895 with each close in one fill and 41.489819 with each in 100 pieces.
- **The band is counted in whole basis points of the mark,** which at a very small mark is narrower than Core's.

## What replaces the protections of the released matcher

| Released | Here |
| --- | --- |
| Pause and exit cooldown, requested by the pool's owner | Nothing to request. Fills that reduce the pool are always quoted; a market that winds down takes no openings. |
| Adaptive price (confidence, volatility, flow and impact terms) | A fixed half-spread and a price line in the position. At an old price nothing opens. Price confidence is checked where the oracle accepts a price. |
| Capacity stored and refreshed from measured depth and equity | Read from the pool's money at every quote; only the depth risk is fixed at `Init`. |
| Per-fill limit | None. The price is the average of the line from where the position starts to where it ends. |

## Proofs (`proofs/`)

No `sorry`, no own axioms. "Rule" statements are about `Policy.quote` for every setting that `Init` accepts; "call"
statements about the program's handler or accepted calls of its entry point in Lean. The build requires `lean-svm --certify` to pass.
Neither that check nor these theorems prove the compiled binary.

| Theorem | About | Statement |
| --- | --- | --- |
| `quote_refuses_only_age_room_or_price`, `cut_off_refused`, `quote_cases` | rule | Every row with a mark, band and quantity is quoted, or refused for an old price, nothing left, or an adding fill whose price does not fit; the price is the line's exact average, rounded once. |
| `answer_is_the_rule`, `answer_depends_only_on_row_money_settings` | call | Once the request's form and accounts pass, the answer or the error is the rule's, of the row, the pool's money and the settings. Two requests that agree in these get the same. |
| `caller_is_no_input`, `quote_runs_as_decided` | call | With the same request to the same two accounts of the pool the program decides the same, refusals before the rule included, whoever signs, whatever the third account and those behind it hold, and at any slot; and a run whose accounts are parsed ends with that decision. |
| `accepted_quotes_agree` | call | Two accepted quotes with the same row, settings and money show the same price and quantity in the context. |
| `adding_carries_half_spread` | rule | Every quoted fill that adds is at least `h` from the mark, rounded up to a tick, against the taker. |
| `quote_good_answer` | call | The context holds an answer in the form and ranges of Core's `MatcherRequest.GoodAnswer`. |
| `mark_or_better` | rule | A quoted price is never better than the mark for the taker, inside the band, the mark itself at an old price. |
| `quote_size_bound` | rule | One quote: a reducing fill does not pass flat; any other ends at the limit of `reach`, which is within `C` and `maxOi`. |
| `added_notional_bound` | rule | One quote that adds leaves at most `min(E, D) / 15` of notional at the quoted mark. Not an invariant. |
| `split_saves_under_a_tick` | rule | At one mark and knee, the one fill is dearer than two adding fills by less than a tick per contract; nothing bounds how much cheaper it is. |
| `reduce_always_quoted` | rule | A fill that reduces the pool is quoted at any price age and capacity, at most `h` from the mark (rounded up to a tick). |
| `init_accepted`, `settings_stay` | call | `Init` needs a fresh, signing account and settings that fit, and writes what was sent; an accepted quote leaves them. |
| `direct_call_writes_only_context` | call | Whoever calls, only the context's data changes and no program is called. |

None of them says that Core executes a quote, or what the pool can lose. Open: a bound on the pool's position over a history of Core's trades (the statements above are per quote, on the numbers
of the request), and `reduce_always_quoted` for accepted calls (it is stated for the rule; that the program's checks pass
is tested, not proved). The certificate does not include `lean-svm`'s read-bounds check, as for upstream's PropAMM.
