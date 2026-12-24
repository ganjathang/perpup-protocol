#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: check-all.sh <built percolator-lean checkout> <built lean-svm checkout>
# Runs every proof check of this generation in sequence, stops at none, and prints a total. Needs the pinned
# Lean toolchain on PATH, Node 20 or later, and about 11 GB of memory (the FEED check).
set -uo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../sources" && pwd)"
pl="$(cd -- "${1:?built percolator-lean checkout required}" && pwd)" || exit 1
svm="$(cd -- "${2:?built lean-svm checkout required}" && pwd)" || exit 1
log="$(mktemp)"
trap 'rm -f -- "$log"' EXIT
passed=0
failed=()
run() {
  local name="$1"; shift
  echo "=== $name"
  if bash "$@" 2>&1 | tee -a "$log"; then passed=$((passed + 1)); else failed+=("$name"); fi
}
run register "$root/register/proofs/check.sh" "$svm"
run policy "$root/policy/proofs/check.sh"
run curve "$root/curve/proofs/check.sh" "$svm"
run feed "$root/feed/proofs/check.sh" "$svm"
run verifier "$root/verifier/proofs/check.sh" "$svm"
run trader "$root/policy/proofs/trader/check.sh" "$pl" "$svm"
run wrapper "$root/wrapper/proofs/check.sh" "$svm"
run freshness "$root/wrapper/proofs/check-freshness.sh" "$svm"

runs=$(awk '/^[0-9]+ theorems checked/ { n += $1 } /^[0-9]+ own and [0-9]+ upstream theorems/ { n += $1; u += $4 } END { print n + 0, u + 0 }' "$log")
read -r own upstream <<<"$runs"
distinct=$(python3 -B - "$root" <<'PY'
import sys
from pathlib import Path
root = Path(sys.argv[1])
sys.path.insert(0, str(root / "tools"))
from check_proofs import theorem_names
print(len({name for path in root.rglob("*.lean") if "proofs" in path.parts for name in theorem_names(path.read_text())}))
PY
)
echo "=== total"
echo "checks passed: $passed of $((passed + ${#failed[@]}))"
echo "theorems of PerpUp: $distinct distinct, $own checked counting a file once per check that uses it; upstream theorems re-checked: $upstream"
if ((${#failed[@]})); then echo "FAILED: ${failed[*]}"; exit 1; fi
