#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Self-test of the Lean proof audit (AuditCore.lean): each deliberately bad module must make
# `#launch_proof_audit` fail with the expected finding, and a clean module must pass.
# Usage: audit-selftest.sh <directory holding a compiled PerpUpCurveFirst/LaunchProofs/AuditCore.olean>
# check.sh runs this after the audit. Works in a temporary directory; nothing is written elsewhere.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
built="$(cd -- "${1:?usage: audit-selftest.sh <stage>}" && pwd)/PerpUpCurveFirst/LaunchProofs"
[[ -f "$built/AuditCore.olean" ]] || { printf 'No compiled AuditCore in %s\n' "$built" >&2; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# name | expected finding | module body
cases=(
  'clean|PASS|theorem ok : 1 + 1 = 2 := rfl'
  'sorryAx|depends on axiom sorryAx|theorem b : 1 = 2 := sorryAx _ false'
  'sorry|depends on axiom sorryAx|theorem b : 1 = 2 := by sorry'
  'nativeDecide|depends on axiom|theorem b : 10 * 10 = 100 := by native_decide'
  'axiomDecl|is an axiom declaration|axiom hidden : 1 = 2'
  'hiddenAxiom|depends on axiom|axiom hidden : 1 = 2
instance : Decidable (1 = 2) := isTrue hidden
theorem b : 1 = 2 := of_decide_eq_true rfl'
  'stringTrick|depends on axiom sorryAx|def s := "--" theorem b : 1 = 2 := sorry'
  'existsSpelling|existential followed by an implication|theorem b : Exists (fun n : Nat => n = 1 → True) := ⟨0, fun _ => trivial⟩'
  'unsafeDecl|is unsafe|unsafe def u : Nat := 1'
  'implementedBy|has implemented_by|def g : Nat := 2
@[implemented_by g] def f : Nat := 1'
  'externDecl|is extern|@[extern "perpup_c_f"] def f (n : Nat) : Nat := n'
  'opaqueDecl|is an opaque declaration|opaque o : Nat'
  'extraFile|is not imported|theorem ok : 1 + 1 = 2 := rfl'
)

failures=0
for entry in "${cases[@]}"; do
  name="${entry%%|*}"; rest="${entry#*|}"; expect="${rest%%|*}"; body="${rest#*|}"
  dir="$tmp/$name/PerpUpCurveFirst/LaunchProofs"
  mkdir -p "$dir"
  cp "$built/AuditCore.olean" "$built/AuditCore.ilean" "$here/AuditCore.lean" "$dir/" 2>/dev/null || cp "$built/AuditCore.olean" "$here/AuditCore.lean" "$dir/"
  printf 'namespace PerpUpCurveFirst.LaunchProofs.Bad\n%s\nend PerpUpCurveFirst.LaunchProofs.Bad\n' "$body" > "$dir/Bad.lean"
  printf 'import PerpUpCurveFirst.LaunchProofs.AuditCore\nimport PerpUpCurveFirst.LaunchProofs.Bad\n#launch_proof_audit\n' > "$dir/TestAudit.lean"
  [[ "$name" == extraFile ]] && printf 'theorem stray : True := trivial\n' > "$dir/Stray.lean"
  root="$tmp/$name"
  (cd "$root" && LEAN_PATH="$root" lean --root=. -o PerpUpCurveFirst/LaunchProofs/Bad.olean PerpUpCurveFirst/LaunchProofs/Bad.lean) \
    > "$root/bad.log" 2>&1 || { printf 'audit self-test %s: the test module did not compile\n' "$name" >&2; failures=1; continue; }
  if (cd "$root" && LEAN_PATH="$root" lean --root=. PerpUpCurveFirst/LaunchProofs/TestAudit.lean) > "$root/audit.log" 2>&1; then
    [[ "$expect" == PASS ]] || { printf 'audit self-test %s: the audit accepted it\n' "$name" >&2; failures=1; }
  else
    if [[ "$expect" == PASS ]] || ! grep -q "$expect" "$root/audit.log"; then
      printf 'audit self-test %s: expected "%s"; got:\n' "$name" "$expect" >&2; head -5 "$root/audit.log" >&2; failures=1
    fi
  fi
done
[[ "$failures" == 0 ]] || exit 1
printf 'launch         audit self-test: %s cases (1 clean, %s rejected as expected)\n' "${#cases[@]}" "$(( ${#cases[@]} - 1 ))"
