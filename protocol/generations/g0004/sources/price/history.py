# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""One recorded hour of two Raydium v4 pools, and what the model says the program makes of it.

`python3 history.py <directory of samples-*.jsonl> > ../../harness/fixtures/price_history.json` reads samples of the
price-week recorder (one call every 4 s; net reserves of the coin and the quote side and the LP count of each pool),
takes the hour in which Fartcoin/SOL times SOL/USDC moved most without a break, and replays it through `model.py`.
"""
import glob
import json
import sys

from model import Refused, look, step

PARAMS = [16, 4, 150, 50, 4, 90, 5, 500]
PAIR = ("Fartcoin/SOL v4", "SOL/USDC v4")
ROWS = 900


def samples(directory):
    for path in sorted(glob.glob(f"{directory}/samples-*.jsonl")):
        header, last = None, {}
        for line in open(path):
            row = json.loads(line)
            if "h" in row:
                header, last = row, {}
                continue
            out = []
            for name in PAIR:
                i = header["pools"].index(name)
                code = row["p"][i]
                value = [int(v) for v in code] if isinstance(code, list) else last.get(name) if code == 1 else None
                last[name] = value
                call = i // header["perCall"]
                out.append(value and (row["s"][call], row["c"][call], value))
            if all(out):
                # both pools of one call
                yield [out[0][0], out[0][1], out[0][2][0], out[0][2][1], out[1][2][0], out[1][2][1]]
            else:
                yield None


def hours(rows):
    """Runs of ROWS samples with no break longer than 60 slots."""
    run = []
    for row in rows:
        if row is None or (run and not 0 < row[0] - run[-1][0] <= 60):
            run = []
        if row is None:
            continue
        run.append(row)
        if len(run) == ROWS:
            yield run
            run = []


def pool(coin, pc):
    return {"vaultCoin": coin, "vaultPc": pc, "owedCoin": 0, "owedPc": 0, "lpCount": 1, "supply": 1}


def case(row):
    _, _, fart, in_sol, sol, usdc = row
    return {"flags": 0, "dec": 6, "unit": 0, "pool": pool(fart, in_sol), "hop": pool(sol, usdc)}


def moved(run):
    spots = [look(case(row))[0] for row in run]
    return (max(spots) - min(spots)) / spots[0]


def main(directory):
    run = max(hours(samples(directory)), key=moved)
    first = look(case(run[0]))[0]
    state = {"mark": first, "pending": first, "pendingSlot": run[0][0], "pendingTime": run[0][1], "run": 0,
             "seeded": False, "params": PARAMS, "price": 0, "conf": 0, "publishTime": 0, "postedSlot": 0, "gap": 0,
             "span": 0, "calm": 0, "settled": 0}
    expect = []
    for row in run[1:]:
        state = step(state, look(case(row)), row[0], row[1])
        expect.append([look(case(row))[0], state["mark"], state["price"], state["gap"], state["settled"], state["run"]])
    json.dump({"params": PARAMS, "rows": run, "expect": expect}, sys.stdout, separators=(",", ":"))
    spots = [e[0] for e in expect]
    print(f"spot {min(spots)}..{max(spots)}", file=sys.stderr)
    published = [e for e in expect if e[2]]
    print(f"published rows {len(published)}, settled {sum(e[4] for e in expect)}, widest published gap "
          f"{max(abs(e[2] - e[0]) * 10_000 // e[0] for e in published)} bps", file=sys.stderr)


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except Refused:
        sys.exit("a recorded row was refused")
