#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Write vectors.json: random rounds and publications with the results of spec/feed_examples.py.

Prices, units, times, slots and venues are drawn with a fixed seed. All arithmetic and every decision
come from the reference model; this file adds the checks the model leaves out (agreement, confidence,
depth, WSOL pairing) in the order of section 8.3, and the account bytes of section 5.3.
Usage: generate_vectors.py [--check]"""
import json
from pathlib import Path
import random
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2] / "spec"))
import feed_examples as model  # noqa: E402

SEED = 20_261_222
SEQUENCES = 32
STEPS = 45
DEPTH_MAX = 10**17
# Seconds between two rounds: ordinary periods and both sides of the cooldown and the lifetime.
GAPS = (5, 10, 25, 30, 30, 30, 30, 45, 58, 58, 60, 299, 300, 301, 1_199, 1_200)
CHASE_GAPS = (10, 25, 30, 30, 30, 45, 58)  # keep a candidate fresh until the cooldown is over


class State:
    """A mint reference: the state of the model and the stored numbers it does not know."""

    def __init__(self):
        self.model = model.MintRef()
        self.stored = None  # numbers of the accepted round


def account_bytes(state):
    m, d = state.model, bytearray(224)
    d[0:8] = b"PUMREF02"

    def put(fmt, at, *values):
        struct.pack_into("<" + fmt, d, at, *values)

    if m.has_history:
        s = state.stored
        put("Bb", 9, 1, m.ref.unit)
        d[15] = s["flags"]
        put("QQqQQQQQ", 48, m.ref.price, s["conf"], m.ref.time, s["posted"], s["obsSlot"], m.ref.signed_slot, *s["depths"])
        d[112:136] = m.ref.digest
        put("HH", 184, *s["venues"])
        if m.selection is not None:
            put("Bb", 11, 1, m.selection)
    if m.armed:
        put("Bb", 13, 1, m.candidate.unit)
        put("qQq", 136, m.armed_at, m.candidate.price, m.candidate.time)
        d[160:184] = m.candidate.digest
        put("QqQ", 188, m.candidate.signed_slot, m.armed_ref_time, m.cand_posted_slot)
    return d.hex()


def fresh_round(step, now, slot):
    return now - step["obsTime"] <= 60 and all(slot - leg["signedSlot"] <= model.FRESH_SLOTS for leg in step["legs"])


def convert(state_wsol, step, now, slot):
    """Steps 3 to 9 of section 8.3. Returns (price, conf, depths in digest order) or an error code."""
    legs, two_hop = step["legs"], step["flags"] == 1
    if not fresh_round(step, now, slot):
        return 1010
    r = dr = 0
    if two_hop:
        ref = state_wsol.model.ref
        if ref is None:
            return model.ERR_WSOL_REFERENCE
        if now - ref.time > 60 or slot - ref.signed_slot > model.FRESH_SLOTS:
            return 1010
        if abs(step["obsSlot"] - state_wsol.stored["obsSlot"]) > 2:
            return model.ERR_WSOL_REFERENCE
        norm = model.normalise_wsol(ref.unit, ref.price, state_wsol.stored["conf"])
        if isinstance(norm, int):
            return norm
        r, dr = norm
    packed = [model.pair_leg(l["venue"], bytes([l["pool"]]) * 32, step["flags"], l["price"], l["conf"], l["depth"], r, dr) for l in legs]
    if model.pair_digest(step["obsSlot"], step["obsTime"], step["unit"], *packed).hex() != step["digest"]:
        return model.ERR_DIGEST
    order = [0, 1] if packed[0] <= packed[1] else [1, 0]
    numbers = [(l["price"], l["conf"], l["depth"]) for l in legs]
    if two_hop:
        numbers = [model.convert_leg(*n, r, dr) for n in numbers]
        if any(not model.REF_MIN <= n[0] < model.REF_MAX for n in numbers):
            return model.ERR_BAND
        if any(n[2] > DEPTH_MAX for n in numbers):
            return 1018
    (pa, ca, _), (pb, cb, _) = numbers
    low, gap = min(pa, pb), abs(pa - pb)
    if gap > low * 100 // 10_000:
        return 1013
    price, conf = low + gap // 2, max(ca, cb) + gap - gap // 2
    if conf > price // 20:
        return 1015
    return price, conf, [numbers[i][2] for i in order]


def draw_price(rng, state, mint, wild):
    """Unit and price near the reference, or anywhere for a first round and a wild move."""
    if state.model.ref is None or wild:
        return rng.randint(-5, 0) if mint == "wsol" else rng.randint(-9, 18), int(10 ** rng.uniform(4, 8 - 1e-9))
    candidate = state.model.candidate if state.model.armed and rng.random() < 0.9 else None
    base = candidate or state.model.ref
    spread = rng.choice((40, 40, 40, 120)) if candidate else rng.choice((50, 600, 2_000, 3_500, 3_501, 6_000))
    price = base.price * (10_000 + rng.randint(-spread, spread)) // 10_000
    shift = rng.choice((0, 0, 0, 0, -1, 1) if candidate else (0, 0, 0, 0, -1, 1, 2, -3, 4, 5))
    unit = base.unit + shift
    if model.UNIT_MIN <= unit <= model.UNIT_MAX:
        scaled = price * 10**shift if shift >= 0 else price // 10**-shift
        if model.REF_MIN <= scaled < model.REF_MAX:
            return unit, scaled
    return base.unit, min(max(price, model.REF_MIN), model.REF_MAX - 1)


def draw_round(rng, state, wsol, mint, now, slot, pools, wild):
    age = rng.choice((0, 1, 2, 2, 2, 5, 20, 45))
    unit, price = draw_price(rng, state, mint, wild)
    flags, norm, obs_slot = 0, None, slot - rng.randint(0, 30)
    paired = wsol.model.ref is not None and now - wsol.model.ref.time <= 60
    if mint == "token" and wsol.model.ref is not None and rng.random() < (0.75 if paired else 0.05):
        norm = model.normalise_wsol(wsol.model.ref.unit, wsol.model.ref.price, wsol.stored["conf"])
    if norm is not None and not isinstance(norm, int):
        flags, obs_slot = 1, wsol.stored["obsSlot"] + rng.choice((-2, -1, 0, 0, 0, 1, 2, 3))
    else:
        norm = (0, 0)
    prices = [price, price + price * rng.choice((0, 0, 0, 0, 1, 10, 10, 50, 50, 99, 100, 101, -100)) // 10_000]
    if flags:
        prices = [max(1, p * 10**6 // norm[0]) for p in prices]
    else:
        prices = [min(max(p, model.REF_MIN), model.REF_MAX - 1) for p in prices]
    venues = rng.sample((1, 2, 3), 2)
    legs, oldest = [], rng.choice((12, 12, 12, 140))  # an old signature may lower the candidate's signed slot
    for venue, p in zip(venues, prices):
        depth = rng.choice((0, rng.randrange(10**9), rng.randrange(10**13), DEPTH_MAX))
        conf = rng.choice((0, p // 1_000, p // 1_000, p // 1_000, p // 500, p // 500, p // 100, p // 40, p // 40, p // 20))
        legs.append({"venue": venue, "pool": venue + 16 * pools, "price": p, "conf": conf, "depth": depth, "signedSlot": slot - rng.randint(0, oldest)})
    wsol_used = list(norm)
    if flags and rng.random() < 0.08:
        wsol_used[rng.randrange(2)] += 1  # signed against another WSOL reference
    step = {"kind": "aggregate", "mint": mint, "unit": unit, "flags": flags, "obsSlot": obs_slot, "obsTime": now - age, "legs": legs, "wsol": wsol_used}
    packed = [model.pair_leg(l["venue"], bytes([l["pool"]]) * 32, flags, l["price"], l["conf"], l["depth"], *wsol_used) for l in legs]
    step["digest"] = model.pair_digest(step["obsSlot"], step["obsTime"], unit, *packed).hex()
    return step


def deliver(step, states, feed, now, slot):
    """Applies a round to the state of `feed` and returns the finished step."""
    state = states[feed, step["mint"]]
    result = convert(states[feed, "wsol"], step, now, slot)
    row, code = None, result
    if not isinstance(result, int):
        price, conf, depths = result
        signed = min(l["signedSlot"] for l in step["legs"])
        rnd = model.Round(price, step["unit"], step["obsTime"], signed, bytes.fromhex(step["digest"]))
        predecessor = states["feed", step["mint"]].model if feed == "successor" else None
        row, outcome = model.aggregate(state.model, rnd, now, predecessor, slot)
        code = outcome if isinstance(outcome, int) else 0
        if state.model.ref is rnd:
            venues = sorted((l["venue"] for l in step["legs"]), key=lambda v: struct.pack("<H", v))
            state.stored = {"conf": conf, "posted": slot, "obsSlot": step["obsSlot"], "depths": depths, "venues": venues, "flags": step["flags"]}
    return step | {"feed": feed, "now": now, "slot": slot, "row": row, "code": code} | ({} if code else {"reference": account_bytes(state)})


def sequence(rng):
    now, extra = 1_000, 0  # the slot clock may run ahead of 2.5 slots per second
    states = {(f, m): State() for f in ("feed", "successor") for m in ("token", "wsol")}
    prices, newest, steps, last = {}, {}, [], {}
    while len(steps) < STEPS:
        armed = [key for key, state in states.items() if state.model.armed]
        repeats = [key for key, (_, seen) in last.items() if now - seen <= 40]
        if repeats and rng.random() < 0.1:
            # The last delivered round once more, from the same records.
            feed, mint = rng.choice(repeats)
            now += rng.randint(0, 3)
            step, observe = last[feed, mint][0], False
        else:
            fresh = [f for f in ("feed", "successor") if (r := states[f, "wsol"].model.ref) and now - r.time <= 30]
            if fresh and rng.random() < 0.4:
                feed, mint, gap = rng.choice(fresh), "token", rng.choice((1, 5, 10, 25))
            elif armed and rng.random() < 0.85:
                (feed, mint), gap = rng.choice(armed), rng.choice(CHASE_GAPS)
            else:
                feed, gap = "successor" if rng.random() < 0.3 else "feed", rng.choice(GAPS)
                mint = "wsol" if rng.random() < 0.35 else "token"
            followed = last.get(("feed", mint)) if feed == "successor" else None
            if followed and now - followed[1] <= 40 and rng.random() < 0.5:
                now += rng.randint(0, 2)
                step = followed[0]  # the round the predecessor has just received
            else:
                now += gap
                extra += rng.choice((0, 0, 0, 0, 40))
                state = states[feed, mint]
                source = states["feed", mint] if feed == "successor" and state.model.ref is None else state
                step = draw_round(rng, source, states[feed, "wsol"], mint, now, model.slot_at(now) + extra, rng.randrange(3), rng.random() < 0.04)
            if not fresh_round(step, now, model.slot_at(now) + extra):
                continue  # Observe refuses it before Aggregate could
            keys = [(feed, mint, leg["venue"], leg["pool"]) for leg in step["legs"]]
            if any(newest.get(k, -1) >= step["obsTime"] for k in keys):
                continue  # a record takes only newer observations
            newest.update({k: step["obsTime"] for k in keys})
            observe = True
        slot = model.slot_at(now) + extra
        done = deliver(step, states, feed, now, slot) | {"observe": observe}
        steps.append(done)
        last[feed, mint] = (step, now)
        token = states["feed", "token"]
        if token.model.ref is not None and rng.random() < 0.3:
            unit = min(18, max(-9, token.model.ref.unit + rng.randint(-1, 9)))
            shown = model.publish(token.model.ref.price, token.model.ref.unit, unit)
            refused = shown in (model.ERR_PUBLISH_FINER, model.ERR_PUBLISH_DOMAIN)
            published = {"kind": "publish", "feed": "feed", "now": now, "slot": slot, "unit": unit, "code": shown if refused else 0, "row": None}
            if not refused:
                ref, conf = token.model.ref, token.stored["conf"] * 10 ** (unit - token.model.ref.unit)
                before = prices.get(unit, {"time": 0, "digest": "", "previous": 0})
                same = (before["time"], before["digest"]) == (ref.time, ref.digest.hex())
                prices[unit] = before if same else {
                    "price": shown, "conf": conf, "time": ref.time, "previous": before["time"], "signedSlot": ref.signed_slot, "digest": ref.digest.hex(),
                    **{k: token.stored[k] for k in ("posted", "obsSlot", "depths", "venues", "flags")}}
                published["shows"] = prices[unit]
            steps.append(published)
    return steps


def render():
    rng = random.Random(SEED)
    sequences = [{"name": f"random sequence {i + 1}", "steps": sequence(rng)} for i in range(SEQUENCES)]
    lines = ",\n".join(json.dumps(s, separators=(",", ":")) for s in sequences)
    return f'{{"seed": {SEED}, "sequences": [\n{lines}\n]}}\n'


def main():
    target, text = HERE / "vectors.json", render()
    if sys.argv[1:] == ["--check"]:
        if target.read_text() != text:
            sys.exit("error: vectors.json differs from its generator")
        return
    if sys.argv[1:]:
        sys.exit("usage: generate_vectors.py [--check]")
    target.write_text(text)


if __name__ == "__main__":
    main()
