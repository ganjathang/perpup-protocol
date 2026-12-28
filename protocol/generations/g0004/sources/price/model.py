# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""The price program's arithmetic once more, over Python's unbounded integers, and cases for the harness.

`python3 model.py <cases> <seed> > vectors.json` writes random and extreme cases with their expected outcome. The
harness writes each case's accounts into the simulator, runs the compiled program once and compares.

The divisions here repeat the program's order of rounding, so that the values can be compared exactly. Each accepted
value is also held to a second formula over exact fractions (`bounds`, and `pyth_exact` for the Pyth conversion).
"""
import json
import math
import random
import sys
from fractions import Fraction

WORD = 1 << 64
MIN_PRICE, MAX_PRICE = 10_000, 10**12
BPS = 10_000
# Constants.lean
SETTLE_GAP_BPS, SETTLE_SAMPLES, SETTLE_SILENCE_SLOTS = 100, 8, 150


class Refused(Exception):
    pass


def need(condition):
    if not condition:
        raise Refused()


def muldiv(a, b, d):
    need(d != 0)
    q = a * b // d
    need(q < WORD)
    return q


def reserves(p):
    coin, pc = p["vaultCoin"], p["vaultPc"]
    need(coin > p["owedCoin"] and pc > p["owedPc"])
    return coin - p["owedCoin"], pc - p["owedPc"]


def burned(p):
    lp, supply = p["lpCount"], p["supply"]
    return muldiv(max(lp - supply, 0), BPS, lp) if lp else 0


def sides(case):
    """Of each pool: the base or wSOL side, and the quote side, net of what is owed."""
    coin, pc = reserves(case["pool"])
    base, quote = (pc, coin) if case["flags"] & 1 else (coin, pc)
    if case["hop"] is None:
        return base, quote, None, None
    qcoin, qpc = reserves(case["hop"])
    sol, usdc = (qpc, qcoin) if case["flags"] & 2 else (qcoin, qpc)
    return base, quote, sol, usdc


def bounds(case):
    """The second formula for the spot: the exact fraction, and how far below it two roundings down may land."""
    base, quote, sol, usdc = sides(case)
    exact = Fraction(quote * 10 ** (case["dec"] + case["unit"]), base)
    if sol is None:
        return math.floor(exact), math.floor(exact)
    exact *= Fraction(usdc, sol)
    return max(0, math.floor(exact - Fraction(usdc, sol))), math.floor(exact)


def look(case):
    """spot, the net quote reserve of each pool in USDC millionths, the burned share of each in basis points."""
    exp = case["dec"] + case["unit"]
    base, quote, sol, usdc = sides(case)
    if sol is None:
        spot = muldiv(quote, 10**exp, base)
        seen = spot, quote, 0, (burned(case["pool"]), 0)
    else:
        per_sol = muldiv(quote, 10**exp, base)
        spot = muldiv(per_sol, usdc, sol)
        seen = spot, muldiv(quote, usdc, sol), usdc, (burned(case["pool"]), burned(case["hop"]))
    low, high = bounds(case)
    assert low <= spot <= high, (case, spot, low, high)
    return seen


def step(s, x, slot, time):
    spot, reserve, hop_reserve, burnt = x
    need(MIN_PRICE <= spot <= MAX_PRICE)
    rest_slots, rest_seconds, gap_slots, cap = s["params"][:4]
    n_min, n_init, floor_bps, cap_bps = s["params"][4:]
    mark, pending = s["mark"], s["pending"]
    seeded, run = s["seeded"], s["run"]
    elapsed = slot - s["pendingSlot"]
    stale = elapsed > gap_slots
    rested = elapsed >= rest_slots and time >= s["pendingTime"] and time - s["pendingTime"] >= rest_seconds
    sample = not stale and rested
    out = dict(s, reserve=reserve, hopReserve=hop_reserve, burned=burnt[0], burnedHop=burnt[1])
    publish = False
    if stale:
        run = 0
        out.update(pending=spot, pendingSlot=slot, pendingTime=time, gap=abs(spot - mark))
    elif not rested:
        out["pending"] = min((pending, spot), key=lambda value: (abs(value - mark), value))
    else:
        if (pending - mark) * (spot - mark) < 0:
            v = mark
        else:
            v = min((pending, spot), key=lambda value: abs(value - mark))
        most = mark * cap // BPS
        moved = max(mark - most, min(v, mark + most))
        cut = moved != v
        run = 0 if not seeded and cut else min(run + 1, 2**32 - 1)
        seeded = seeded or run >= n_init
        publish = seeded and run >= n_min
        mark = moved
        out.update(mark=mark, pending=spot, pendingSlot=slot, pendingTime=time, gap=abs(v - mark))
    unsettle = stale or elapsed > SETTLE_SILENCE_SLOTS or out["gap"] > mark * SETTLE_GAP_BPS // BPS
    calm = 0 if unsettle else min(s["calm"] + 1, 2**32 - 1) if sample and s["calm"] < 2**32 - 1 else s["calm"]
    settled = 0 if unsettle else 1 if sample and seeded and calm >= SETTLE_SAMPLES else s["settled"]
    span = 0 if run == 0 else s["span"] + elapsed if sample else s["span"]
    out.update(run=run, seeded=seeded, calm=calm, settled=settled, span=span)
    if publish:
        conf = min(max(abs(spot - mark), mark * floor_bps // BPS), mark * cap_bps // BPS)
        out.update(price=mark, conf=conf, publishTime=time, postedSlot=slot)
    return out


def pyth(case, slot, time):
    """The conversion over exact fractions: the price rounded down, the confidence up."""
    p, s = case["pyth"], case["state"]
    price, conf, published = p["price"], p["conf"], p["publishTime"]
    need(0 < price < 2**63)
    need(published >= 0 and p["postedSlot"] <= slot)
    need(published <= time + 30)
    need(published >= time or time - published <= s["maxAge"])
    need(published >= s["storedTime"])
    need(conf <= math.floor(Fraction(price * s["confLimit"], BPS)) < WORD)
    need(-18 <= p["expo"] <= 0)
    k = s["unit"] + 6 + p["expo"]
    need(abs(k) <= 19)
    scale = Fraction(10) ** k
    out = math.floor(price * scale)
    need(MIN_PRICE <= out <= MAX_PRICE)
    up = math.ceil(conf * scale)
    return {"price": out, "conf": up, "publishTime": published, "postedSlot": p["postedSlot"]}


def word(r):
    """A word: small, around a power of two or of ten, or anything."""
    kind = r.randrange(5)
    if kind == 0:
        return r.randrange(0, 4)
    if kind == 1:
        return max(0, min(WORD - 1, (1 << r.randrange(0, 65)) + r.randrange(-2, 3)))
    if kind == 2:
        return max(0, min(WORD - 1, 10 ** r.randrange(0, 20) + r.randrange(-2, 3)))
    return r.randrange(0, 1 << r.randrange(1, 65))


def pool(r):
    if r.random() < 0.7:
        scale = 10 ** r.randrange(3, 15)
        coin, pc = r.randrange(scale, 100 * scale), r.randrange(scale, 100 * scale)
        owed = (r.randrange(0, coin // 100 + 1), r.randrange(0, pc // 100 + 1))
        lp = r.randrange(1, 10**14)
    else:
        coin, pc, lp = word(r), word(r), word(r)
        owed = (r.choice([0, word(r), max(coin - 1, 0), coin]), r.choice([0, word(r), max(pc - 1, 0), pc]))
    supply = r.choice([0, lp, max(lp - 1, 0), r.randrange(0, lp + 1), word(r)])
    return {"vaultCoin": coin, "vaultPc": pc, "owedCoin": owed[0], "owedPc": owed[1], "lpCount": lp, "supply": supply}


def price_case(r):
    hop = pool(r) if r.random() < 0.5 else None
    for _ in range(100):
        dec = r.choice([0, 5, 6, 9, 18, r.randrange(0, 19)])
        unit = r.randrange(-9, 19)
        if 0 <= dec + unit <= 19:
            break
    else:
        dec, unit = 9, 0
    case = {"flags": r.randrange(0, 4 if hop else 2), "dec": dec, "unit": unit, "pool": pool(r), "hop": hop}
    if r.random() < 0.8:
        fitting = []
        for d in (0, 5, 6, 9, 12, 18):
            for u in range(-9, 19):
                if 0 <= d + u <= 19:
                    try:
                        if MIN_PRICE <= look(dict(case, dec=d, unit=u))[0] <= MAX_PRICE:
                            fitting.append((d, u))
                    except Refused:
                        pass
        if fitting:
            case["dec"], case["unit"] = r.choice(fitting)
    try:
        spot = look(case)[0]
    except Refused:
        spot = 10**9
    centre = max(MIN_PRICE, min(MAX_PRICE, spot))

    def near():
        span = r.choice([0, 1, centre // 10_000, centre // 100, centre // 2, centre])
        value = centre + r.randrange(-span, span + 1)
        return r.choice([max(MIN_PRICE, min(MAX_PRICE, value)), centre, MIN_PRICE, MAX_PRICE] if r.random() < 0.1
                        else [max(MIN_PRICE, min(MAX_PRICE, value))])

    cap = r.choice([1, 50, 1000, r.randrange(1, 1001)])
    rest_slots = r.choice([1, 16, r.randrange(1, 200)])
    n_min = r.choice([1, 4, r.randrange(1, 100)])
    n_init = r.choice([n_min, 90, n_min + r.randrange(0, 100)])
    n_init = max(n_init, n_min)
    floor_bps = r.choice([0, 5, r.randrange(0, 10_001)])
    params = [rest_slots, r.choice([0, 4, r.randrange(0, 100)]), rest_slots + r.choice([1, 134, r.randrange(1, 300)]),
              cap, n_min, n_init, floor_bps, r.choice([floor_bps, 10_000, r.randrange(floor_bps, 10_001)])]
    slot, time = 1_000_000 + r.randrange(0, 1000), 1_700_000_000 + r.randrange(0, 1000)
    pending_slot = slot - r.choice([0, rest_slots - 1, rest_slots, params[2], params[2] + 1, r.randrange(0, 400)])
    pending_time = time - r.choice([-1, 0, params[1], max(params[1] - 1, 0), r.randrange(0, 200)])
    run = r.choice([0, n_min - 1, n_init - 1, n_init, 2**32 - 1, r.randrange(0, 200)])
    state = {"mark": near(), "pending": near(), "pendingSlot": pending_slot, "pendingTime": pending_time,
             "run": run, "seeded": r.random() < 0.5, "params": params,
             "price": word(r), "conf": word(r), "publishTime": r.randrange(0, 2**62), "postedSlot": word(r),
             "gap": r.choice([0, 1, word(r)]), "span": r.randrange(0, 2**40),
             "calm": r.choice([0, SETTLE_SAMPLES - 1, SETTLE_SAMPLES, r.randrange(0, 100)]), "settled": r.randrange(2)}
    case.update(state=state, slot=slot, time=time)
    try:
        case["expect"] = step(state, look(case), slot, time)
    except Refused:
        case["expect"] = None
    return case


def init_case(r, case):
    """`Init` on the same reserves. No mirrored rounding: the spot between the bounds of the exact fraction."""
    out = {"flags": case["flags"], "dec": case["dec"], "unit": case["unit"], "pool": case["pool"], "hop": case["hop"]}
    try:
        base, quote, sol, usdc = sides(out)
        low, high = bounds(out)
        # a value on the way that does not fit a word is refused
        steps = [Fraction(quote * 10 ** (out["dec"] + out["unit"]), base)]
        if sol is not None:
            steps.append(Fraction(quote * usdc, sol))
        need(all(math.floor(value) < WORD for value in steps) and high < WORD)
        need(high >= MIN_PRICE and low <= MAX_PRICE)
        first = quote if sol is None else math.floor(Fraction(quote * usdc, sol))
        share = lambda p: math.floor(Fraction(max(p["lpCount"] - p["supply"], 0) * BPS, p["lpCount"])) if p["lpCount"] else 0
        out["expect"] = {"low": low, "high": high, "sure": low >= MIN_PRICE and high <= MAX_PRICE, "reserve": first,
                         "hopReserve": 0 if sol is None else usdc, "burned": share(out["pool"]),
                         "burnedHop": 0 if sol is None else share(out["hop"])}
    except Refused:
        out["expect"] = None
    return out


def pyth_case(r):
    slot, time = 1_000_000, 1_700_000_000

    def mostly(good, *odd):
        return good if r.random() < 0.85 else r.choice(odd)

    unit = r.randrange(-9, 19)
    expo = mostly(r.choice([-8, -5, 0, -18, r.randrange(-18, 1)]), -19, 1)
    want = 10 ** r.randrange(4, 12) * r.randrange(1, 10)
    k = unit + 6 + expo
    price = max(1, min(want * 10 ** max(0, -k) // 10 ** max(0, k), 2**63 - 1))
    price = mostly(price, 0, -1, 2**63 - 1, word(r) % 2**63)
    conf = mostly(r.choice([0, 1, abs(price) // 1000, abs(price) // 20]), abs(price) // 20 + 1, word(r))
    max_age = r.choice([1, 120, 86_400])
    published = time - mostly(r.choice([-30, 0, max_age, r.randrange(0, max_age + 1)]), -31, max_age + 1)
    state = {"unit": unit, "maxAge": max_age, "confLimit": mostly(r.choice([500, 10_000]), 0, r.randrange(0, 10_001)),
             "storedTime": mostly(r.choice([0, published, published - 1]), published + 1)}
    p = {"price": price, "conf": conf, "expo": expo, "publishTime": published,
         "postedSlot": slot - mostly(r.choice([0, 5]), -1)}
    case = {"state": state, "pyth": p, "slot": slot, "time": time}
    try:
        case["expect"] = pyth(case, slot, time)
    except Refused:
        case["expect"] = None
    return case


def main(count, seed):
    r = random.Random(seed)
    cases = [price_case(r) for _ in range(count)]
    pyths = [pyth_case(r) for _ in range(count // 3)]
    inits = [init_case(r, case) for case in cases]
    json.dump({"pool": cases, "pyth": pyths, "init": inits}, sys.stdout, separators=(",", ":"))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
