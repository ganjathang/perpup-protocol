#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
"""Compute of Register.ProposeRelease on a real local validator.

Loads the accounts of the measured case into a new solana-test-validator on the loopback address, sends the signed
proposal and compares the release record with the specified bytes. The validator and its ledger are removed afterwards.
Usage: validator_compute.py <path to solana-test-validator> [--config candidates/register.json] [--port 43899]"""
import argparse
import base64
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import urllib.request

import run

TIMES = slice(520, 536)  # proposedAt and eligibleAt, which depend on the clock
BUILTIN_OWNER = "NativeLoader1111111111111111111111111111111"
NOT_LOADED = {"11111111111111111111111111111111", "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"}


def rpc(port, method, *params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    request = urllib.request.Request(f"http://127.0.0.1:{port}", body, {"Content-Type": "application/json"})
    answer = json.load(urllib.request.urlopen(request, timeout=10))
    if "error" in answer:
        raise ValueError(f"{method}: {answer['error']}")
    return answer["result"]


def wait_for(what, attempt, seconds=60):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        try:
            if (value := attempt()) is not None:
                return value
        except OSError:
            pass
        time.sleep(0.5)
    raise ValueError(f"no {what} within {seconds} seconds")


def write_accounts(fixture, folder):
    """Doubles every balance, because the validator asks for more rent per byte than the simulator."""
    folder.mkdir()
    for a in fixture["accounts"]:
        if a["owner"] == BUILTIN_OWNER or a["pubkey"] in NOT_LOADED:
            continue
        account = {"lamports": 2 * a["lamports"], "data": [base64.b64encode(bytes(a["data"])).decode(), "base64"], "owner": a["owner"],
                   "executable": a["executable"], "rentEpoch": 0, "space": len(a["data"])}
        (folder / f"{a['pubkey']}.json").write_text(json.dumps({"pubkey": a["pubkey"], "account": account}))


def measure(port, fixture, sign):
    # Genesis programs run from slot 1 on; before that the validator refuses transactions.
    wait_for("second slot", lambda: rpc(port, "getSlot", {"commitment": "confirmed"}) >= 2 or None)
    blockhash = rpc(port, "getLatestBlockhash", {"commitment": "confirmed"})["value"]["blockhash"]
    fund = rpc(port, "getMinimumBalanceForRentExemption", len(fixture["expected"]))
    transaction = base64.b64encode(sign(blockhash, fund)).decode()
    signature = rpc(port, "sendTransaction", transaction, {"encoding": "base64", "preflightCommitment": "confirmed"})
    options = {"commitment": "confirmed", "maxSupportedTransactionVersion": 0}
    meta = wait_for("confirmation", lambda: rpc(port, "getTransaction", signature, options))["meta"]
    if meta["err"] is not None:
        raise ValueError(f"the proposal failed: {meta['err']} {meta['logMessages']}")
    account = rpc(port, "getAccountInfo", fixture["release"], {"commitment": "confirmed", "encoding": "base64"})["value"]
    got, expected = bytearray(base64.b64decode(account["data"][0])), bytearray(fixture["expected"])
    got[TIMES] = expected[TIMES] = bytes(16)
    if got != expected:
        raise ValueError("the release record differs from the specified bytes")
    return meta["computeUnitsConsumed"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("validator", type=Path)
    parser.add_argument("--config", type=Path, default=run.HERE / "candidates/register.json")
    parser.add_argument("--port", type=int, default=43899, help="RPC port; the next 40 ports are used too")
    args = parser.parse_args()
    config = args.config.resolve()
    _, programs, fixtures = run.load_config(config)
    run.check_hashes(run.digests(programs), json.loads(config.with_suffix(".sha256.json").read_text()))
    env = os.environ | {f"HARNESS_{role.upper()}_ELF": str(path) for role, path in programs.items()}
    env |= {"HARNESS_PROFILE": "baseline", "HARNESS_FIXTURES": str(fixtures), "CARGO_TARGET_DIR": str(run.HERE / "target")}
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)

        def case(**extra):
            command = ["cargo", "test", "--locked", "--offline", "--release", "--test", "register", "--", "--ignored", "proposal_for_a_validator"]
            subprocess.run(command, cwd=run.HERE, env=env | {"VALIDATOR_FIXTURE": folder} | extra, check=True, stdout=subprocess.DEVNULL)

        def sign(blockhash, fund):
            case(VALIDATOR_BLOCKHASH=blockhash, VALIDATOR_FUND=str(fund))
            return (work / "transaction.bin").read_bytes()

        case()
        fixture = json.loads((work / "fixture.json").read_text())
        write_accounts(fixture, work / "accounts")
        p = args.port
        command = [args.validator, "--reset", "--quiet", "--ledger", work / "ledger", "--bind-address", "127.0.0.1", "--rpc-port", p, "--gossip-port", p + 2,
                   "--faucet-port", p + 3, "--dynamic-port-range", f"{p + 10}-{p + 40}", "--account-dir", work / "accounts"]
        validator = subprocess.Popen([str(c) for c in command], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            units = measure(p, fixture, sign)
            version = rpc(p, "getVersion")["solana-core"]
        finally:
            validator.terminate()
            validator.wait(30)
    print(f"ProposeRelease on solana-test-validator {version}: {units} compute units for the whole transaction, release record as specified")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
