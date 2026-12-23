#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Reference model of FEED v3 (INTERFACE.md sections 8.2 to 8.8).

It models the pair digest, the reference band, the cross-unit comparison,
the transition table of `Aggregate`, the unit selection and `Publish`, and
the two-hop conversion with digest reconstruction, and prints the worked
examples E1 to E5 of section 8.8 plus the arithmetic bounds quoted in
sections 8.4 and 8.6.

Run `python3 feed_examples.py`. Expected digests, prices, transition times and
stored state are asserted as literals, so a non-zero exit code means the model
and the specification disagree. The model is integer-only where the program
is; `Fraction` appears only where the off-chain publisher turns a token price
into a signed representation.

Scope: it models the arithmetic and the ordered transitions. It does not model
account ownership, byte layouts, signatures, freshness of the records passed
to `Aggregate`, or source-slot pairing; E5 models the cooldown with direct
rounds. Standard library only.
"""
from __future__ import annotations

import hashlib
import struct
from dataclasses import dataclass
from fractions import Fraction
from typing import Optional

UNIT_MIN, UNIT_MAX = -9, 18
REF_MIN, REF_MAX = 10_000, 100_000_000  # reference band, upper bound excluded
PUBLISH_MIN, PUBLISH_MAX = 10_000, 10**12  # price domain of a price account
ELIGIBLE_MIN, ELIGIBLE_MAX = 10_000_000, 1_000_000_000  # retained selection
CHOOSE_MIN = 30_000_000  # lower edge of a newly chosen selection
MAX_COMPARE_DISTANCE = 4
MAX_PUBLISH_DISTANCE = 8
ARMING_LIFETIME_S = 1_200
COOLDOWN_S = 300
FRESH_S, FRESH_SLOTS = 60, 286  # sources/slots.mjs
AGREEMENT_BPS = 100
MAX_DEPTH = 10**17
BPS = 10_000

ERR_NOT_NEWER = 1011
ERR_PUBLISH_FINER = 1034
ERR_PUBLISH_DOMAIN = 1035
ERR_BAND = 1009
ERR_DEPTH = 1018
ERR_WSOL_REFERENCE = 1023
ERR_DIGEST = 1039

# Expected values of the two-hop vector, as literals (price, confidence, depth).
TWO_HOP_DIGEST = "0a1d9802dccc6e06e3c4c647504cfefe81f8f77ec419999a"
TWO_HOP_LEG_A = (30_024_690, 60_079, 749_866_650_000)
TWO_HOP_LEG_B = (30_084_739, 67_653, 449_919_990_000)
TWO_HOP_ROUND = (30_054_714, 97_678)


def slot_at(seconds: int) -> int:
    """Local slot of a local time in the examples: 2.5 slots per second."""
    return seconds * 5 // 2


# --- section 8.2: round identity -------------------------------------------


def pair_leg(venue, pool, flags, price, conf, depth, ref_price=0, ref_conf=0) -> bytes:
    return struct.pack("<H32sBQQQQQ", venue, pool, flags, price, conf, depth, ref_price, ref_conf)


def pair_digest(obs_slot: int, obs_time: int, unit: int, leg_a: bytes, leg_b: bytes) -> bytes:
    first, second = sorted((leg_a, leg_b))
    header = struct.pack("<Qqb", obs_slot, obs_time, unit)
    return hashlib.sha256(b"PERPUP_PAIR_V1" + header + first + second).digest()[:24]


# --- section 8.2: the publisher's representation ---------------------------


def coarsest_representation(token_price: Fraction, finest_duty: Optional[int] = None):
    """Coarsest unit whose floored price is inside the reference band.

    `finest_duty` is the finest unit of any unresolved market of the mint;
    the reference unit may not be coarser than it.
    """
    top = UNIT_MAX if finest_duty is None else min(UNIT_MAX, finest_duty)
    for unit in range(top, UNIT_MIN - 1, -1):
        price = int(token_price * 10**6 * Fraction(10) ** unit)
        if REF_MIN <= price < REF_MAX:
            return unit, price
    return None


# --- section 8.4: comparison ------------------------------------------------


def at_coarser_unit(p_a: int, u_a: int, p_b: int, u_b: int):
    """Both prices at the coarser unit, or None when the distance is 5 or more."""
    distance = u_a - u_b
    if abs(distance) > MAX_COMPARE_DISTANCE:
        return None
    coarser = max(u_a, u_b)
    return p_a * 10 ** (coarser - u_a), p_b * 10 ** (coarser - u_b)


def allowance_bps(dt: int) -> int:
    return min(3_500, 500 + 50 * min(dt, 1_000))


def inside(p: int, u: int, p0: int, u0: int, dt: int) -> bool:
    pair = at_coarser_unit(p, u, p0, u0)
    if pair is None:
        return False
    a, b = pair
    return abs(a - b) * BPS <= b * allowance_bps(dt)


def agrees(p: int, u: int, pc: int, uc: int) -> bool:
    pair = at_coarser_unit(p, u, pc, uc)
    if pair is None:
        return False
    a, b = pair
    return abs(a - b) * BPS <= min(a, b) * AGREEMENT_BPS


# --- section 8.6: selection -------------------------------------------------


def select(price: int, ref_unit: int, in_force: Optional[int]) -> Optional[int]:
    if in_force is not None:
        k = in_force - ref_unit
        if 0 <= k <= MAX_COMPARE_DISTANCE and ELIGIBLE_MIN <= price * 10**k < ELIGIBLE_MAX:
            return in_force
    k = next(k for k in range(MAX_COMPARE_DISTANCE + 1) if price * 10**k >= CHOOSE_MIN)
    chosen = ref_unit + k
    if chosen <= UNIT_MAX:
        return chosen
    k = UNIT_MAX - ref_unit
    return UNIT_MAX if ELIGIBLE_MIN <= price * 10**k < ELIGIBLE_MAX else None


# --- section 8.3: Publish ---------------------------------------------------


def publish(ref_price: int, ref_unit: int, unit: int):
    distance = unit - ref_unit
    if distance < 0:
        return ERR_PUBLISH_FINER
    if distance > MAX_PUBLISH_DISTANCE:
        return ERR_PUBLISH_DOMAIN
    factor = 10**distance
    if ref_price > PUBLISH_MAX // factor:
        return ERR_PUBLISH_DOMAIN
    return ref_price * factor


# --- section 8.4: the transition table --------------------------------------


@dataclass(frozen=True)
class Round:
    price: int
    unit: int
    time: int  # obsTime
    signed_slot: int
    digest: bytes


@dataclass
class MintRef:
    has_history: bool = False
    ref: Optional[Round] = None
    selection: Optional[int] = None
    armed: bool = False
    armed_at: int = 0
    armed_ref_time: int = 0
    candidate: Optional[Round] = None
    cand_posted_slot: int = 0  # local slot at which the candidate was stored


def make_round(price: int, unit: int, time: int, signed_slot: Optional[int] = None) -> Round:
    """A direct round whose two venues report the same price.

    The digest covers the observation slot and time, not the signed slot.
    """
    obs_slot = slot_at(time)
    conf = price // 1_000
    leg_a = pair_leg(1, bytes([1]) * 32, 0, price, conf, 10**9)
    leg_b = pair_leg(2, bytes([2]) * 32, 0, price, conf, 10**9)
    signed = obs_slot if signed_slot is None else signed_slot
    return Round(price, unit, time, signed, pair_digest(obs_slot, time, unit, leg_a, leg_b))


def aggregate(
    state: MintRef,
    rnd: Round,
    now: int,
    predecessor: Optional[MintRef] = None,
    slot: Optional[int] = None,
):
    """Apply one validated round. Returns (row, result). Mutates `state`."""
    slot = slot_at(now) if slot is None else slot
    inherited = False
    if state.has_history:
        base, selection = state.ref, state.selection
    elif predecessor is not None and predecessor.has_history:
        base, selection, inherited = predecessor.ref, predecessor.selection, True
    else:
        base, selection = None, None

    def clear_arming():
        state.armed, state.armed_at, state.armed_ref_time = False, 0, 0
        state.candidate, state.cand_posted_slot = None, 0

    def store_candidate():
        state.candidate, state.cand_posted_slot = rnd, slot

    def accept(row, label):
        state.ref, state.has_history = rnd, True
        clear_arming()
        state.selection = select(rnd.price, rnd.unit, selection)
        return row, label

    if base is None:
        return accept(1, "accept (first round)")
    live = (
        state.armed
        and 0 <= now - state.armed_at < ARMING_LIFETIME_S
        and state.armed_ref_time == base.time
    )
    if rnd.digest == base.digest and rnd.time == base.time:
        if inherited:
            # Adopt: own history from the inherited reference, selection retained,
            # a live arming against that same reference preserved unchanged.
            state.ref, state.has_history, state.selection = rnd, True, selection
            if not live:
                clear_arming()
            return 2, "adopt (the predecessor's reference becomes the successor's own)"
        return 2, "no-op (duplicate of the reference)"
    if rnd.time <= base.time:
        return 3, ERR_NOT_NEWER

    cand = state.candidate
    if live and rnd.digest == cand.digest:
        return 4, "no-op (duplicate of the candidate)"
    if live and rnd.time <= cand.time:
        return 5, ERR_NOT_NEWER
    if inside(rnd.price, rnd.unit, base.price, base.unit, rnd.time - base.time):
        return accept(6, "accept (inside the allowance)")
    if not live:
        state.armed, state.armed_at, state.armed_ref_time = True, now, base.time
        store_candidate()
        return 7, "arm"
    cand_fresh = now - cand.time <= FRESH_S and slot - cand.signed_slot <= FRESH_SLOTS
    if now - state.armed_at >= COOLDOWN_S and cand_fresh and agrees(rnd.price, rnd.unit, cand.price, cand.unit):
        return accept(8, "accept (confirmation)")
    store_candidate()
    return 9, "replace the candidate"


# --- section 8.3: two-hop conversion and digest reconstruction ---------------


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def normalise_wsol(ref_unit: int, ref_price: int, ref_conf: int):
    """WSOL price and confidence at unit 0 (step 4), or an error code."""
    if not -8 <= ref_unit <= 0:
        return ERR_WSOL_REFERENCE
    factor = 10 ** (-ref_unit)
    if ref_price > PUBLISH_MAX // factor:
        return ERR_WSOL_REFERENCE
    return ref_price * factor, ref_conf * factor


def convert_leg(p_t: int, c_t: int, d_w: int, r: int, d_r: int):
    """Step 6: price, confidence and depth of one two-hop venue in quote atoms."""
    p = p_t * r // 10**6
    upper = ceil_div((p_t + c_t) * (r + d_r), 10**6)
    lower = max(p_t - c_t, 0) * max(r - d_r, 0) // 10**6
    return p, max(upper - p, p - lower), d_w * max(r - d_r, 0) // 10**6


def aggregate_two_hop(obs_slot, obs_time, unit, venue_a, venue_b, stored_digest, wsol):
    """Steps 4 to 9 for a two-hop round.

    A venue is (venue id, pool, price, confidence, depth) as signed, in WSOL
    atoms. `wsol` is the WSOL reference (unit, price, confidence) in force.
    Returns (price, confidence, depth A, depth B) or an error code. Depth A is that
    of the first leg in canonical order, whatever the order of the arguments.
    """
    norm = normalise_wsol(*wsol)
    if isinstance(norm, int):
        return norm
    r, d_r = norm

    def leg(venue):
        return pair_leg(venue[0], venue[1], 1, *venue[2:], r, d_r)

    venue_a, venue_b = sorted((venue_a, venue_b), key=leg)
    if pair_digest(obs_slot, obs_time, unit, leg(venue_a), leg(venue_b)) != stored_digest:
        return ERR_DIGEST
    (pa, ca, da), (pb, cb, db) = (convert_leg(p, c, d, r, d_r) for _, _, p, c, d in (venue_a, venue_b))
    lo, hi = min(pa, pb), max(pa, pb)
    if not (REF_MIN <= pa < REF_MAX and REF_MIN <= pb < REF_MAX):
        return ERR_BAND
    if max(da, db) > MAX_DEPTH:
        return ERR_DEPTH
    assert (hi - lo) * BPS <= lo * AGREEMENT_BPS
    price = lo + (hi - lo) // 2
    conf = max(ca, cb) + ((hi - lo) - (hi - lo) // 2)
    assert conf <= price // 20
    return price, conf, da, db


# --- examples ----------------------------------------------------------------


def check(actual, expected, what):
    assert actual == expected, f"{what}: expected {expected!r}, got {actual!r}"


def example_bounds():
    print("== Bounds (sections 8.4, 8.6, 8.3) ==")
    operand = (REF_MAX - 1) * 10**MAX_COMPARE_DISTANCE
    product = operand * BPS
    print(f"largest comparison operand at distance 4: {operand:,}")
    print(f"largest comparison product with 10,000:   {product:,} (u64 max {2**64 - 1:,})")
    check(operand, 999_999_990_000, "operand")
    assert product < 2**64
    # distance 5 or more is always outside: the smaller scaled value exceeds 1.35 x the larger
    assert REF_MIN * 10**5 * BPS > (REF_MAX - 1) * (BPS + 3_500)
    print("distance 5 or more: outside for every pair of band prices (checked at the extremes)")
    retain = max(k for k in range(28) if REF_MIN * 10**k < ELIGIBLE_MAX)
    pub = max(d for d in range(28) if isinstance(publish(REF_MIN, 0, d), int) and publish(REF_MIN, 0, d) > ERR_PUBLISH_DOMAIN)
    print(f"largest distance of a retained selection: {retain}")
    print(f"largest distance of a valid publication:  {pub}")
    check(retain, 4, "retain distance")
    check(pub, 8, "publish distance")
    check(publish(REF_MIN, -9, 18), ERR_PUBLISH_DOMAIN, "publish at distance 27")
    check(publish(REF_MIN, 0, -1), ERR_PUBLISH_FINER, "publish finer")
    lo_ref = Fraction(REF_MIN, 10**6) / Fraction(10) ** UNIT_MAX
    hi_ref = Fraction(REF_MAX, 10**6) / Fraction(10) ** UNIT_MIN
    lo_grad = Fraction(ELIGIBLE_MIN, 10**6) / Fraction(10) ** UNIT_MAX
    print(f"reference domain per whole token:  {float(lo_ref):.0e} <= X < {float(hi_ref):.0e} quote")
    print(f"graduation domain per whole token: {float(lo_grad):.0e} <= X < {float(hi_ref):.0e} quote")
    check((lo_ref, hi_ref, lo_grad), (Fraction(1, 10**20), Fraction(10**11), Fraction(1, 10**17)), "domains")
    print()


def drive(state, token_price, now, expect_rows, period=30):
    """Publish `token_price` every `period` seconds from `now` until it is the reference."""
    rows = []
    while True:
        unit, price = coarsest_representation(Fraction(token_price))
        row, result = aggregate(state, make_round(price, unit, now - 2), now)
        rows.append(row)
        if state.ref.price == price and state.ref.unit == unit:
            check(rows, expect_rows, f"rows for {token_price}")
            return now, (unit, price), rows
        now += period


def example_e1():
    print("== E1: oscillation around each window edge (no market duty) ==")
    state = MintRef()
    plan = [
        ("a", "2999", (-2, 29_990_000), -1, [1], 1_000, 299_900_000),
        ("b", "3001", (-2, 30_010_000), -1, [6], 1_030, 300_100_000),
        ("c", "2999", (-2, 29_990_000), -1, [6], 1_060, 299_900_000),
        ("d", "99.90", (0, 99_900_000), 0, [7] + [9] * 9 + [8], 1_390, 99_900_000),
        ("e", "100.10", (-1, 10_010_000), 0, [6], 1_420, 100_100_000),
        ("f", "1000.10", (-2, 10_001_000), -1, [7] + [9] * 9 + [8], 1_750, 100_010_000),
        ("g", "999.90", (-1, 99_990_000), -1, [6], 1_780, 99_990_000),
    ]
    now = 1_000
    print("step | token price | signed (unit, price) | rows | accepted at | selection | published price")
    for step, token_price, signed, selection, rows, accepted_at, expect_shown in plan:
        started = now
        now, got, got_rows = drive(state, token_price, now, rows)
        check(got, signed, f"E1 {step} representation")
        check(state.selection, selection, f"E1 {step} selection")
        shown = publish(state.ref.price, state.ref.unit, state.selection)
        check((now, shown), (accepted_at, expect_shown), f"E1 {step} time and published price")
        check((state.armed, state.candidate), (False, None), f"E1 {step} arming cleared")
        row_text = str(got_rows[0]) if len(got_rows) == 1 else f"{got_rows[0]}, {len(got_rows) - 2} x 9, {got_rows[-1]}"
        print(
            f"{step} | {token_price} | ({signed[0]}, {signed[1]:,}) | {row_text} | "
            f"{started} to {now} | {selection} | {shown:,}"
        )
        now += 30
    first_b = select(30_010_000, -2, None)
    print(f"had step b been the first round: selection {first_b}, published {publish(30_010_000, -2, first_b):,}")
    check((first_b, publish(30_010_000, -2, first_b)), (-2, 30_010_000), "E1 first-round b")
    print()


def example_e2():
    print("== E2: publication in any order ==")
    ref_unit, ref_price = -2, 29_990_000
    for order in ((-2, -1), (-1, -2), (-1, -1, -2, -2)):
        shown = {unit: publish(ref_price, ref_unit, unit) for unit in order}
        check(shown, {-2: 29_990_000, -1: 299_900_000}, "E2")
        print(f"order {order}: unit -2 shows {shown[-2]:,}, unit -1 shows {shown[-1]:,}")
    state = MintRef()
    aggregate(state, make_round(ref_price, ref_unit, 998), 1_000)
    second = make_round(2_999_000, -3, 998)
    check(aggregate(state, second, 1_001), (3, ERR_NOT_NEWER), "E2 second representation")
    print("a second representation (-3, 2,999,000) of the same observation time: row 3, refused 1011")
    print()


def example_e3():
    print("== E3: stale candidate, and expiry ==")

    def armed_state():
        state = MintRef()
        aggregate(state, make_round(1_000_000, 0, 0), 0)
        return state

    state = armed_state()
    steps = [(100, 1_500_000, 98, 7), (1_150, 1_520_000, 1_148, 9), (1_160, 1_515_000, 1_158, 8)]
    for now, price, t, row in steps:
        got_row, result = aggregate(state, make_round(price, 0, t), now)
        check(got_row, row, f"E3 at {now}")
        check(state.armed_at, {7: 100, 9: 100, 8: 0}[row], f"E3 armedAt at {now}")
        print(f"now {now:>5}: round ({price:,}, t {t}) -> row {got_row}, {result}; armedAt {state.armed_at}")
    check(state.ref.price, 1_515_000, "E3 reference")

    state = armed_state()
    for now, price, t, row in steps[:2]:
        aggregate(state, make_round(price, 0, t), now)
    got_row, result = aggregate(state, make_round(1_515_000, 0, 1_308), 1_310)
    check((got_row, state.armed_at), (7, 1_310), "E3 variant")
    print(f"variant, now  1310: round (1,515,000, t 1308) -> row {got_row}, {result}; armedAt {state.armed_at}")
    got_row, _ = aggregate(state, make_round(1_516_000, 0, 1_578), 1_580)
    check(got_row, 9, "E3 variant replace")
    got_row, _ = aggregate(state, make_round(1_517_000, 0, 1_607), 1_609)
    check(got_row, 9, "E3 variant too early")
    got_row, result = aggregate(state, make_round(1_518_000, 0, 1_608), 1_610)
    check(got_row, 8, "E3 variant confirm")
    print(f"variant: rows 9 at 1580 and 1609, then row {got_row} at 1610 ({result})")

    state = armed_state()
    aggregate(state, make_round(1_500_000, 0, 98), 100)
    got = aggregate(state, make_round(1_010_000, 0, 97), 101)
    check(got, (5, ERR_NOT_NEWER), "candidate ordering")
    print("candidate at t 98, then an inside round at t 97: row 5, refused 1011")
    cand = make_round(1_520_000, 0, 400)  # observed and signed at slot 1,000
    check(aggregate(state, cand, 400)[0], 9, "candidate replaced at 400")
    check((cand.signed_slot, state.candidate), (1_000, cand), "stored candidate")
    late = make_round(1_520_500, 0, 458)
    # 59 s later the local chain has advanced one slot more than the limit: fresh by time, not by signed slot
    got_row, _ = aggregate(state, late, 459, slot=1_001 + FRESH_SLOTS)
    check((got_row, state.candidate, state.armed_at), (9, late, 100), "candidate slot freshness")
    # control: one slot earlier the same round confirms
    control = armed_state()
    aggregate(control, make_round(1_500_000, 0, 98), 100)
    aggregate(control, cand, 400)
    check(aggregate(control, late, 459, slot=1_000 + FRESH_SLOTS)[0], 8, "candidate fresh at the slot limit")
    print("candidate 59 s old but its signed slot one beyond the limit: row 9, replaced, not confirmed; at the limit: row 8")
    print()


def example_e4():
    print("== E4: successor program ==")
    t_round = make_round(50_000_000, -3, 998)

    succ = MintRef()
    row, result = aggregate(succ, t_round, 1_000, predecessor=MintRef())
    check(row, 1, "E4 empty predecessor")
    print(f"empty predecessor: row {row}, {result}")

    pred, succ = MintRef(), MintRef()
    aggregate(pred, make_round(50_000_000, -3, 968), 970)
    aggregate(pred, t_round, 1_000)  # predecessor first
    row, result = aggregate(succ, t_round, 1_001, predecessor=pred)
    check((row, succ.has_history, succ.selection), (2, True, pred.selection), "E4 predecessor first")
    print(f"predecessor receives the round first: row {row}, {result}; selection {succ.selection}")

    pred, succ = MintRef(), MintRef()
    aggregate(pred, make_round(50_000_000, -3, 968), 970)
    row, result = aggregate(succ, t_round, 1_000, predecessor=pred)  # successor first
    check((row, succ.has_history), (6, True), "E4 successor first")
    print(f"successor receives the round first: row {row}, {result}")
    later = make_round(51_000_000, -3, 1_028)
    aggregate(pred, later, 1_030)
    check(succ.ref, t_round, "E4 independence")
    print("a later predecessor round leaves the successor unchanged")

    pred, succ = MintRef(), MintRef()
    aggregate(pred, make_round(50_000_000, -3, 968), 970)
    big = make_round(80_000_000, -3, 998)
    row, _ = aggregate(succ, big, 1_000, predecessor=pred)
    check(row, 7, "E4 arm against predecessor")
    aggregate(pred, make_round(52_000_000, -3, 1_028), 1_030)  # predecessor advances
    nxt = make_round(52_100_000, -3, 1_058)
    row, result = aggregate(succ, nxt, 1_060, predecessor=pred)
    check((row, succ.armed), (6, False), "E4 arming void after predecessor advance")
    print(f"successor armed, predecessor advances, next round: row {row}, {result}; arming cleared")

    # Adoption preserves a live arming against the unchanged inherited reference.
    pred, succ = MintRef(), MintRef()
    old = make_round(50_000_000, -3, 968)
    aggregate(pred, old, 970)
    big = make_round(80_000_000, -3, 998)
    check(aggregate(succ, big, 1_000, predecessor=pred)[0], 7, "E4 adopt: arm")
    row, _ = aggregate(succ, old, 1_001, predecessor=pred)
    check(row, 2, "E4 adopt: row")
    check(
        (succ.has_history, succ.ref, succ.selection, succ.armed, succ.armed_at, succ.armed_ref_time, succ.candidate),
        (True, old, pred.selection, True, 1_000, 968, big),
        "E4 adopt: arming and candidate preserved",
    )
    check(succ.ref.price, 50_000_000, "E4 adopt: reference price")
    repl = make_round(80_100_000, -3, 1_268)
    check(aggregate(succ, repl, 1_270)[0], 9, "E4 adopt: replacement inside the cooldown")
    check((succ.armed_at, succ.candidate), (1_000, repl), "E4 adopt: cooldown not restarted")
    conf = make_round(80_200_000, -3, 1_298)
    check(aggregate(succ, conf, 1_299)[0], 9, "E4 adopt: 299 s is too early")
    conf = make_round(80_300_000, -3, 1_299)
    check(aggregate(succ, conf, 1_300)[0], 8, "E4 adopt: confirmation at armedAt + 300")
    check((succ.ref.price, succ.armed, succ.candidate), (80_300_000, False, None), "E4 adopt: confirmed state")
    print("armed at 1000, adopts the unchanged predecessor reference at 1001: row 2, arming and candidate kept;")
    print("  replacement at 1270 (row 9), too early at 1299 (row 9), confirmation at 1300 (row 8), reference 80,300,000")

    # Sequence A: a successor that always receives a superseded round makes no progress.
    pred, succ = MintRef(), MintRef()
    rounds = [make_round(50_000_000 + 1_000 * i, -3, 1_000 + 10 * i) for i in range(10)]
    aggregate(pred, rounds[0], 1_000)
    rows = []
    for i in range(1, 10):
        aggregate(pred, rounds[i], rounds[i].time)  # predecessor is at round i
        delivered = rounds[i - 1]  # the successor receives round i - 1, 11 s after its observation
        rows.append(aggregate(succ, delivered, delivered.time + 11, predecessor=pred))
    check(rows, [(3, ERR_NOT_NEWER)] * 9, "E4 sequence A rows")
    check((succ.has_history, succ.ref, succ.armed), (False, None, False), "E4 sequence A state")
    print("sequence A: nine deliveries of the superseded round, each 11 s old: row 3 every time, no history")

    # Sequence B: an arming does not survive a change of the inherited reference.
    pred, succ = MintRef(), MintRef()
    aggregate(pred, make_round(50_000_000, -3, 968), 970)
    check(aggregate(succ, make_round(80_000_000, -3, 998), 1_000, predecessor=pred)[0], 7, "E4 sequence B arm")
    check(aggregate(succ, make_round(80_100_000, -3, 1_268), 1_270, predecessor=pred)[0], 9, "E4 sequence B replace")
    check(aggregate(pred, make_round(52_000_000, -3, 1_278), 1_280)[0], 6, "E4 sequence B predecessor advance")
    outside = make_round(80_200_000, -3, 1_298)
    row, _ = aggregate(succ, outside, 1_300, predecessor=pred)
    check(
        (row, succ.armed_at, succ.armed_ref_time, succ.candidate, succ.has_history),
        (7, 1_300, 1_278, outside, False),
        "E4 sequence B: armed anew, no confirmation under the old cooldown",
    )
    print("sequence B: armed 1000, replaced 1270, predecessor advances 1280, agreeing outside round at 1300:")
    print("  row 7 with armedAt 1300 (not row 8)")
    print()


def example_e5():
    print("== E5: loss of the WSOL reference ==")
    ref_time = 1_000
    fresh = lambda now: now - ref_time <= FRESH_S
    check((fresh(1_060), fresh(1_061)), (True, False), "E5 freshness boundary")
    print("WSOL refTime 1000: time-fresh through 1060, time-stale from 1061")
    armed_at = 2_000
    # rounds arrive 2 s old, so a candidate is `period + 2` s old at the next round
    for period, expect_confirmed in ((30, 2_300), (45, 2_315), (58, 2_348)):
        state = MintRef()
        aggregate(state, make_round(20_000_000, 0, armed_at - 62), armed_at - 60)
        now = armed_at
        price = 30_000_000
        for _ in range(100):
            row, _ = aggregate(state, make_round(price, 0, now - 2), now)
            if row == 8:
                break
            now += period
            price += 1_000
        check((row, now), (8, expect_confirmed), f"E5 confirmation with period {period}")
        assert now <= armed_at + COOLDOWN_S + period
        print(f"rounds every {period} s after arming at {armed_at}: confirmed at {now} (bound {armed_at + COOLDOWN_S + period})")
    # a round already 20 s old when accepted is not fresh 60 s later
    state = MintRef()
    aggregate(state, make_round(20_000_000, 0, 1_900), 1_940)
    aggregate(state, make_round(30_000_000, 0, 1_980), 2_000)
    now, rows = 2_000, []
    for _ in range(8):
        now += 60
        rows.append(aggregate(state, make_round(30_000_000 + now, 0, now - 20), now)[0])
    check(set(rows), {9}, "E5 aged rounds")
    print("rounds every 60 s that are 20 s old on arrival: every round is row 9, never confirmed")
    print()


def example_digest():
    print("== Pair digest test vector (section 8.2) ==")
    leg_a = pair_leg(1, bytes([1]) * 32, 0, 29_990_000, 29_990, 10**9)
    leg_b = pair_leg(2, bytes([2]) * 32, 0, 29_990_000, 29_990, 10**9)
    one = pair_digest(2_495, 998, -2, leg_a, leg_b)
    check(one, pair_digest(2_495, 998, -2, leg_b, leg_a), "digest symmetry")
    check(one.hex(), "005ce6224706e3c727979d6de05554efca4ec3ec64882adb", "direct digest bytes")
    print("obsSlot 2495, obsTime 998, unit -2, venues 1 and 2, pools 0x01.. and 0x02..,")
    print("price 29,990,000, confidence 29,990, depth 1,000,000,000, reference inputs 0:")
    print(f"digest = {one.hex()}")
    print()


def example_candidate_slots():
    print("== Slots of a candidate (sections 5.3, 8.4) ==")
    state = MintRef()
    check(aggregate(state, make_round(20_000_000, -2, 798, 1_995), 800, slot=2_000)[0], 1, "reference")
    for slot, price, time, signed, row in ((4_000, 40_000_000, 1_598, 4_000, 7), (4_001, 40_100_000, 1_599, 3_851, 9)):
        check(aggregate(state, make_round(price, -2, time, signed), 1_600, slot=slot)[0], row, f"row at slot {slot}")
        check((state.cand_posted_slot, state.candidate.signed_slot), (slot, signed), "posted and signed slot")
    check(aggregate(state, make_round(20_100_000, -2, 1_600), 1_602, slot=4_005)[0], 6, "acceptance")
    check((state.armed, state.candidate, state.cand_posted_slot), (False, None, 0), "cleared arming")
    print("a replacement may carry a lower signed slot (4,000 to 3,851); the posted slot is the local one (4,000 to 4,001)")
    print()


def example_two_hop():
    print("== Two-hop vector (sections 8.2, 8.3) ==")
    wsol = (-1, 15_012_345, 15_012)  # WSOL reference: 150.12345 quote, signed at unit -1
    r, d_r = normalise_wsol(*wsol)
    check((r, d_r), (150_123_450, 150_120), "normalised WSOL price and confidence")
    venue_a = (1, bytes([1]) * 32, 200_000, 200, 5_000_000_000)  # 0.2 WSOL per lot
    venue_b = (2, bytes([2]) * 32, 200_400, 250, 3_000_000_000)
    obs_slot, obs_time, unit = 2_495, 998, -4
    legs = [pair_leg(v, pool, 1, p, c, d, r, d_r) for v, pool, p, c, d in (venue_a, venue_b)]
    digest = pair_digest(obs_slot, obs_time, unit, legs[0], legs[1])
    check(digest, pair_digest(obs_slot, obs_time, unit, legs[1], legs[0]), "two-hop leg reversal")
    check(digest.hex(), TWO_HOP_DIGEST, "two-hop digest bytes")
    check(convert_leg(200_000, 200, 5_000_000_000, r, d_r), TWO_HOP_LEG_A, "venue A converted")
    check(convert_leg(200_400, 250, 3_000_000_000, r, d_r), TWO_HOP_LEG_B, "venue B converted")
    for a, b in ((venue_a, venue_b), (venue_b, venue_a)):
        got = aggregate_two_hop(obs_slot, obs_time, unit, a, b, digest, wsol)
        check(got, (*TWO_HOP_ROUND, TWO_HOP_LEG_A[2], TWO_HOP_LEG_B[2]), "two-hop round: price, confidence and depths in canonical order")
    print(f"WSOL reference (-1, 15,012,345, 15,012): r = {r:,}, dR = {d_r:,}")
    print(f"venue A (200,000, 200, 5,000,000,000) -> price, confidence, depth {TWO_HOP_LEG_A}")
    print(f"venue B (200,400, 250, 3,000,000,000) -> price, confidence, depth {TWO_HOP_LEG_B}")
    print(f"round price {TWO_HOP_ROUND[0]:,}, confidence {TWO_HOP_ROUND[1]:,}; digest = {digest.hex()}")
    # the same normalised values from another representation leave the digest valid
    same = (-2, 1_501_234, 1_501)
    check(normalise_wsol(*same), (150_123_400, 150_100), "a different normalised value")
    exact = (0, 150_123_450, 150_120)
    check(normalise_wsol(*exact), (r, d_r), "unchanged normalised value")
    check(aggregate_two_hop(obs_slot, obs_time, unit, venue_a, venue_b, digest, exact)[0], TWO_HOP_ROUND[0], "unchanged")
    print("a WSOL update with the same normalised price and confidence: digest still matches")
    for changed in ((-1, 15_012_346, 15_012), (-1, 15_012_345, 15_013), same):
        check(aggregate_two_hop(obs_slot, obs_time, unit, venue_a, venue_b, digest, changed), ERR_DIGEST, "changed WSOL")
    print("a changed normalised WSOL price or confidence: refused 1039 before conversion")
    # the depth limit applies to the converted depth
    for depth, expected in ((1_001_001_001_001_001, (10_000, 411, 10**17 - 1, 10**17 - 1)), (1_001_001_001_001_002, ERR_DEPTH)):
        deep = [(v, pool, 100, 4, depth) for v, pool, *_ in (venue_a, venue_b)]
        deep_digest = pair_digest(obs_slot, obs_time, unit, *(pair_leg(v, pool, 1, p, c, d, 10**8, 10**5) for v, pool, p, c, d in deep))
        check(aggregate_two_hop(obs_slot, obs_time, unit, *deep, deep_digest, (-1, 10**7, 10**4)), expected, "converted depth at its limit")
    print("a converted depth of 100,000,000,000,000,099: refused 1018")
    check(normalise_wsol(1, 15_012_345, 15_012), ERR_WSOL_REFERENCE, "WSOL unit above 0")
    check(normalise_wsol(-8, 10_001, 1), ERR_WSOL_REFERENCE, "WSOL price above the domain at unit 0")
    print()


if __name__ == "__main__":
    example_bounds()
    example_e1()
    example_e2()
    example_e3()
    example_e4()
    example_e5()
    example_digest()
    example_candidate_slots()
    example_two_hop()
    print("all assertions passed")
