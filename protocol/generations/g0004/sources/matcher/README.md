<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Matcher

The program that quotes prices for the pool's portfolio in Core's trade with a matcher (Op 23). One account per pool,
no state besides settings written once. **In development, not deployed.**

## Instructions

| Instruction | Accounts | What it does |
| --- | --- | --- |
| `Init` (op 0) | context (writable, signer, fresh, 232 bytes) | Writes the pool's portfolio, market number, depth risk `D`, half-spread `h`, slope `k`, slope above the capacity `s`, `maxOi` and the capacity at this time `C0` (not 0). No instruction changes them. |
| `Quote` (op 2, sent by Core) | context (writable), the pool's portfolio, instructions sysvar | Answers one row. Writes the first 32 bytes of the context, calls nothing. |

There is no owner, update or pause.

## The rule (`PerpUpG0004/Matcher/Policy.lean`)

`E` is the pool's booked money (capital plus locked margin) as Core settled it before asking. `n` is the pool's position
from the request. The capacity is `C = floor(min(E, D) / 15 / mark)` contracts. All distances are from the mark, against
the taker; the average of a fill is rounded outward to a price tick once.

| Fill | Quantity | Distance |
| --- | --- | --- |
| Reduces the pool's position | up to `n` | `h` |
| Opens or adds | up to `C - |n|` | the average of the line below over the contracts filled |
| Opens or adds, taker held to "only reduce" | up to `maxOi - |n|` | the same line, continued |
| At an old price or in wind-down | only fills that reduce the pool | none: exactly the mark |

The line at position `x`: `h + k * x / C` up to the capacity, then `h + k + s * (x - C) / max(C, C0)`, and never more
than Core's band (`imBps - mmBps`). `C0` keeps the price of leaving moderate when the pool has lost money and `C` is
small or 0; `C` still limits openings. With `C = 0` the line starts at `h + k`, so nothing divides by zero. One fill
never takes the pool through flat.

**Where the price does not fit.** An opening, a fill that adds to the pool while the taker is not held to "only
reduce", is quoted only if the line's whole distance, at least `h`, is a price from 1 to Core's highest and inside the
band. It is never quoted at a cut-off price: the matcher refuses it (`execPriceClamp`). That happens at marks near the
highest price for a buying taker, and where the band is less than `h` or less than a price tick (below a mark of 6 at a
band of 1,667 basis points). Fills that reduce the pool, and closes that add to it, stay quoted at the cut-off price, so
that leaving stays possible.

**When is a taker held to "only reduce"?** Only if the running top-level instruction is a trade with a matcher
of the program that owns the pool's portfolio and an order in it says so, with the direction and quantity of the row.
Core then refuses the fill if it does more than reduce. Through another program nothing can be read, and the capacity
applies.

Working values for `Init`: `h = 20`, `k = 3`, `s = 800` basis points, `C0` the capacity at that time and `maxOi` twice
that. They are not calibrated. The program does not read them.

## A quote is not a fill

Core executes a quoted fill only if the pool can fund what it takes over. A fill that reduces the pool needs nothing. A
fill that adds to it, such as a taker's close that the pool takes over, is refused when the pool's money, plus the spread
it receives, less its fee, does not cover the maintenance margin of the new position, or with the credit for unpaid
gains the initial margin. So a pool that has little money beyond the margin of what it holds refuses such closes,
whatever this program quotes; the taker then needs another counterparty or waits for the pool to be funded.
`poolCanFund` in the client estimates this before signing, for a pool refreshed in this market. It leaves out the
rounding of a side that was cut, additional margin and the pool's other positions.

## Limits

- **A close at a cut-off price can cost the pool its fee.** The pool then takes the position for less than `h`, at
  the worst for nothing: it loses at most its trading fee on that fill, at 10 basis points 1,000 quote units per
  contract at the highest price. The bound is per fill and adds up over many. As Core rounds each fee up, many tiny
  closes cost the pool more than one large one: at a mark of 5 millionths, a million closes of one position atom cost it
  one quote unit.
- **The capacity limits openings only.** It is not an invariant: after money leaves the pool or the price rises, the
  position can stand above it.
- **The "only reduce" exemption can be used to get in.** Two accounts of one person can open against each other and hand
  one side to the pool. The pool takes up to `maxOi`, at the price of the line: with the working values, two capacities
  cost 222.25 basis points on average, against 21.5 for one capacity opened directly.
- **That price does not hold when most of the money is gone.** When the pool's money has fallen to about 5 percent of
  what it had at `Init`, the slope no longer fully offsets what can be gained by opening against oneself and handing one
  side to the pool.
- **A price that is known before the mark reaches it can be traded on.** The pool loses at most its position times the
  move. Only the half-spread stands against it: at 20 basis points and Core steps of 75, one step pays.
- **Splitting can save, and can cost more.** At one mark and capacity, two fills save less than a price tick per
  contract (proved) and can pay more than one, as each is rounded up. In real trades the spread of a fill is booked
  before the next is quoted, so the capacity grows: above the capacity, where the line is steep, the later pieces are
  then a little cheaper. With `maxOi` twice `C0` and the working values this returns at most about 1.1 percent of what
  was paid, plus rounding, as long as nothing but the splitter's own spread changes the pool's money, every piece is of
  the same kind (an opening or a verified close) and the price is not cut off. Outside that the bound does not apply:
  gains that become payable between two pieces raise the capacity too, and on a side that was cut the pieces do not end
  at the same position as one fill. The rounding that matters is one position atom of capacity at very small
  capacities: it can give a splitter a discount of at most about 0.16 quote units at the highest allowed price,
  in proportion to the price, for each fill that is split, however many pieces it is cut into. Against one fill, 100 pieces save 0.67 basis
  points closing 200 contracts across a capacity of 100, and 3.04 closing 150 while the pool holds 50 at a capacity
  of 5. In 100 round trips of 200 contracts at one mark, each
  close in 100 pieces, the taker pays 361.723344 instead of 362.263, which is 0.539656 less.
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
statements about accepted calls of the program's entry point, whose compiled binary `lean-svm --certify` relates to it.

| Theorem | About | Statement |
| --- | --- | --- |
| `quote_refuses_only_age_room_or_price`, `cut_off_refused`, `quote_cases` | rule | Every row with a mark, band and quantity is quoted, or refused for an old price, nothing left, or an opening whose price does not fit; the price is the line's exact average, rounded once. |
| `opening_carries_half_spread` | rule | Every quoted opening is at least `h` from the mark, rounded up to a tick, against the taker. |
| `quote_good_answer` | call | The context holds an answer in the form and ranges of Core's `MatcherRequest.GoodAnswer`. |
| `mark_or_better` | rule | A quoted price is never better than the mark for the taker, inside the band, the mark itself at an old price. |
| `quote_size_bound` | rule | One quote: a reducing fill does not pass flat; an opening not `C`; another fill not `maxOi`. |
| `split_saves_under_a_tick` | rule | At one mark and capacity, the one fill is dearer than two adding fills by less than a tick per contract; nothing bounds how much cheaper it is. |
| `reduce_always_quoted` | rule | A fill that reduces the pool is quoted at any price age and capacity, at most `h` from the mark (rounded up to a tick). |
| `init_accepted`, `settings_stay` | call | `Init` needs a fresh, signing account and settings that fit, and writes what was sent; an accepted quote leaves them. |
| `direct_call_writes_only_context` | call | Whoever calls, only the context's data changes and no program is called. |

None of them says that Core executes a quote, or what the pool can lose. Open: a bound on the pool's position over a history of Core's trades (the statements above are per quote, on the numbers
of the request), and `reduce_always_quoted` for accepted calls (it is stated for the rule; that the program's checks pass
is tested, not proved). The certificate does not include `lean-svm`'s read-bounds check, as for upstream's PropAMM.
