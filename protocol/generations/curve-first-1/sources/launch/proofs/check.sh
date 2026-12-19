#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Checks the Launch proofs (README.md in this directory) against the Launch module of one build stage.
# Usage: check.sh <launch stage directory> <lean-svm library directory> [compile record file]
#   The stage is the directory build-launch.sh writes (PerpUpCurveFirst/LaunchTerms.olean and Launch.olean of the
#   same identity profile); ../../../build.sh calls this after building the Launch.
# Fails if any proof file is not in MODULES (or a listed module is missing), if the heuristic source lint
# (../../../proof-source-audit.mjs, a fast pre-check) finds an escape hatch, if Lean rejects any module, or if the
# authoritative Lean audit (AuditCore.lean, run by Audit.lean over the elaborated environment) finds a non-standard
# axiom, an axiom/opaque/unsafe/implemented_by/extern declaration, an `∃ … → …` conclusion, or a module set that
# differs from the files on disk. Then audit-selftest.sh checks that the audit rejects one bad module per bypass.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
stage="${1:?usage: check.sh <launch stage> <lean-svm lib>}"
lib="${2:?usage: check.sh <launch stage> <lean-svm lib>}"
record="${3:-}"   # optional: file to which each compiled proof source is appended (build.sh coverage record)
[[ -f "$stage/PerpUpCurveFirst/Launch.olean" ]] || { printf 'No compiled Launch module in %s\n' "$stage" >&2; exit 1; }
stage="$(cd -- "$stage" && pwd)"
lib="$(cd -- "$lib" && pwd)"

# Dependency order. Every .lean file in this directory must be listed, and every listed module must exist.
MODULES=(Common Arith Sell BuyLink StateMachine Dispatch Solvency Claim Sanity AuditCore Audit)

listed="$(printf '%s\n' "${MODULES[@]}" | sort)"
present="$(cd "$here" && ls -1 *.lean | sed 's/\.lean$//' | sort)"
if [[ "$listed" != "$present" ]]; then
  printf 'Launch proof files and the checked module list differ:\n' >&2
  diff <(printf '%s\n' "$listed") <(printf '%s\n' "$present") >&2 || true
  exit 1
fi

# Heuristic lint first (fast); the Lean audit below is authoritative.
node "$here/../../../proof-source-audit.mjs" "$here"/*.lean

out="$stage/PerpUpCurveFirst/LaunchProofs"
rm -rf "$out"
mkdir -p "$out"
for module in "${MODULES[@]}"; do
  cp "$here/$module.lean" "$out/$module.lean"
  log="$out/$module.log"
  (cd "$stage" && LEAN_PATH="$lib:$stage" lean --root=. -o "PerpUpCurveFirst/LaunchProofs/$module.olean" \
    "PerpUpCurveFirst/LaunchProofs/$module.lean") > "$log" 2>&1 || {
      printf 'Lean check failed for PerpUpCurveFirst.LaunchProofs.%s:\n' "$module" >&2
      grep -A12 'error' "$log" | head -40 >&2
      exit 1
    }
  if grep -q "declaration uses 'sorry'" "$log"; then
    printf 'PerpUpCurveFirst.LaunchProofs.%s uses sorry\n' "$module" >&2
    exit 1
  fi
  [[ -z "$record" ]] || printf "sources/launch/proofs/%s.lean\n" "$module" >> "$record"
done
audit="$(grep -o 'launch proofs: .*' "$out/Audit.log" || true)"
[[ -n "$audit" ]] || { printf 'Lean proof audit did not report; log: %s\n' "$out/Audit.log" >&2; exit 1; }
printf 'launch         %s\n' "$audit"
"$here/audit-selftest.sh" "$stage"
