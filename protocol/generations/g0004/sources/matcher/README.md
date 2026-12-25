<!-- SPDX-License-Identifier: Apache-2.0 -->
<!-- SPDX-FileCopyrightText: 2026 The PerpUp Authors -->
# Matcher

The program that quotes prices for the pool's portfolio in Core's trade with a matcher (Op 23). One account per pool,
no state besides settings written once. **In development, not deployed.**

## Instructions

| Instruction | Accounts | What it does |
| --- | --- | --- |
| `Init` (op 0) | context (writable, signer, fresh, 224 bytes) | Writes the pool's portfolio, market number, depth risk `D`, half-spread `h`, slope `k`, slope above the capacity `s` and `maxOi`. No instruction changes them. |
| `Quote` (op 2, sent by Core) | context (writable), the pool's portfolio, instructions sysvar | Answers one row. Writes the first 32 bytes of the context, calls nothing. |

There is no owner, update or pause.

## The rule (`PerpUpG0004/Matcher/Policy.lean`)

`E` is the pool's booked money (capital plus locked margin) as Core settled it before asking. `n` is the pool's position
from the request. The capacity is `C = floor(min(E, D) / 15 / mark)` contracts. All distances are from the mark, against
the taker, rounded outward.

| Fill | Quantity | Distance |
| --- | --- | --- |
| Reduces the pool's position | up to `n` | `h` |
| Opens or adds | up to `C - |n|` | the average of the line below over the contracts filled |
| Opens or adds, taker held to "only reduce" | up to `maxOi - |n|` | the same line, continued |
| At an old price or in wind-down | only fills that reduce the pool | none: exactly the mark |

The line at position `x`: `h + k * x / C` up to the capacity, then `h + k + s * (x - C) / C`, and never more than Core's
band (`imBps - mmBps`). With `C = 0` the line is at the band from the first contract: the limit of the formula as `C`
goes to 0, so nothing divides by zero and a closing taker can still leave. One fill never takes the pool through flat.

**When is a taker held to "only reduce"?** Only if the running top-level instruction is a trade with a matcher
of the program that owns the pool's portfolio and an order in it says so, with the direction and quantity of the row.
Core then refuses the fill if it does more than reduce. Through another program nothing can be read, and the capacity
applies.

Working values for `Init`: `h = 20`, `k = 3`, `s = 200` basis points, `maxOi` twice the capacity at that time. They are
not calibrated. The program does not read them.

## Limits

- **The capacity limits openings only.** It is not an invariant: after money leaves the pool or the price rises, the
  position can stand above it.
- **The "only reduce" exemption can be used to get in.** Two accounts of one person can open against each other and hand
  one side to the pool. The pool takes up to `maxOi`, at the price of the line: with the working values, two capacities
  cost 72.25 basis points on average, against 21.5 for one capacity opened directly.
- **A small or drained pool** (`C` near 0, or a position far above `C`) quotes closes that add to it at or near the edge
  of the band.
- **A price that is known before the mark reaches it can be traded on.** The pool loses at most its position times the
  move. Only the half-spread stands against it: at 20 basis points and Core steps of 75, one step pays.
- **Splitting.** At one mark and capacity, two fills save less than a price tick per contract (proved). In real trades
  the spread of the first fill is booked before the second, the capacity grows slightly, and above the capacity this is
  worth a few more ticks.
- **A very small mark** makes the band, counted in whole basis points of the mark, narrower than Core's.

## What replaces the protections of the released matcher

| Released | Here |
| --- | --- |
| Pause and exit cooldown, requested by the pool's owner | Nothing to request. Fills that reduce the pool are always quoted; a market that winds down takes no openings. |
| Adaptive price (confidence, volatility, flow and impact terms) | A fixed half-spread and a price line in the position. At an old price nothing opens. Price confidence is checked where the oracle accepts a price. |
| Capacity stored and refreshed from measured depth and equity | Read from the pool's money at every quote; only the depth risk is fixed at `Init`. |
| Per-fill limit | None. The price depends on where the position starts and ends, so splitting gains nothing. |

## Proofs (`proofs/`)

No `sorry`, no own axioms. "Rule" statements are about `Policy.quote` for every setting that `Init` accepts; "call"
statements about accepted calls of the program's entry point, whose compiled binary `lean-svm --certify` relates to it.

| Theorem | About | Statement |
| --- | --- | --- |
| `quote_never_overflows`, `quote_cases` | rule | Every row with a mark, band and quantity is answered or refused for an old price or nothing left; the price is exactly the line's average. |
| `quote_good_answer` | call | The context holds an answer that Core's `MatcherRequest.GoodAnswer` accepts. |
| `mark_or_better` | rule | Never better than the mark for the taker, inside the band, the mark itself at an old price. |
| `exposure_bound` | rule | Reducing fills end at flat; openings end at `C`; all other fills at `maxOi`. |
| `split_no_gain` | rule | Two adding fills together stay less than one tick per contract under the one fill. |
| `reduce_always_quoted` | rule | A fill that reduces the pool is quoted at any price age and capacity, at most `h` from the mark. |
| `init_accepted`, `settings_stay` | call | `Init` needs a fresh, signing account and writes what was sent; no quote changes it. |
| `direct_call_harmless` | call | Whoever calls, only the context's data changes and no program is called. |

Open: a bound on the pool's position over a history of Core's trades (the statements above are per quote, on the numbers
of the request), and `reduce_always_quoted` for accepted calls (it is stated for the rule; that the program's checks pass
is tested, not proved). The certificate does not include `lean-svm`'s read-bounds check, as for upstream's PropAMM.
