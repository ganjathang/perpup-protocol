#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Reproducible runner for the PerpUp AnTT model, fixture, and Generation 2 universal proof checks.
# Fetches pinned upstream commits of anthropics/rattle and aeyakovenko/svm-antt, arranges them in the exact
# relative layout svm-antt's unmodified antt-project.json expects, builds `antt` if needed, and runs
# `antt check --no-cache src` in a disposable project directory.
#
# Optional environment variables:
#   ANTT_WORK_DIR     Working directory for upstream checkouts/build (default: protocol/.build/antt-check)
#   ANTT_BIN          Path to a prebuilt `antt` binary (skips building from source)
#   ANTT_BIN_SHA256   Expected SHA-256 hex digest of ANTT_BIN; fails closed on mismatch when set
#   ANTT_CACHE_BIN    Destination path to atomically save the built `antt` binary (for CI caching)
#   RATTLE_DIR        Existing clean anthropics/rattle checkout at RATTLE_REV (read-only)
#   SVM_ANTT_DIR      Existing clean aeyakovenko/svm-antt checkout at SVM_ANTT_REV (read-only)
set -euo pipefail

ROOT="$(cd -P "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)"
ANTT_SRC_DIR="$ROOT/conformance/antt"
WORK="${ANTT_WORK_DIR:-$ROOT/protocol/.build/antt-check}"

RATTLE_REPO="https://github.com/anthropics/rattle.git"
RATTLE_REV="3237c1496bb7566637d2bacf51c67d8c984d4e56"
SVM_ANTT_REPO="https://github.com/aeyakovenko/svm-antt.git"
SVM_ANTT_REV="c2e6cc17554550dbc2bcf3d65459b849867623d9"
EXPECTED_DECLS=279
MODULES=(ReopenModel ReopenSuccess ReopenRefusal CollectModel CollectFixtures G2SettlePositionedModel G2ForwardPricingModel G2TwoHopAggregateModel G2UnderfundedResetModel)

tmp_bin=""
PROJ=""
STAGE_SRC=""
cleanup() {
  if [ -n "$tmp_bin" ]; then rm -f "$tmp_bin"; fi
  if [ -n "$PROJ" ]; then rm -rf "$PROJ"; fi
  if [ -n "$STAGE_SRC" ]; then rm -rf "$STAGE_SRC"; fi
}
trap cleanup EXIT

fail() {
  printf 'antt-check: %s\n' "$*" >&2
  exit 1
}

verify_checkout() {
  local dir="$1" expected="$2" label="$3"
  [ -e "$dir/.git" ] || fail "$label checkout missing git directory: $dir"
  local actual
  actual="$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)"
  [ "$actual" = "$expected" ] || fail "$label commit mismatch: expected $expected, got ${actual:-unknown}"
  local dirty
  dirty="$(git -C "$dir" --no-optional-locks status --porcelain --untracked-files=normal)"
  [ -z "$dirty" ] || fail "$label checkout has uncommitted changes: $dir"
}

fetch_pinned() {
  local repo="$1" rev="$2" dest="$3" label="$4"
  if [ -e "$dest/.git" ]; then
    verify_checkout "$dest" "$rev" "$label"
    return
  fi
  if [ -e "$dest" ]; then
    fail "$label destination already exists without a git directory: $dest"
  fi
  mkdir -p "$dest"
  git -C "$dest" init -q
  git -C "$dest" remote add origin "$repo"
  git -C "$dest" fetch -q --depth 1 origin "$rev"
  git -C "$dest" checkout -q --detach FETCH_HEAD
  verify_checkout "$dest" "$rev" "$label"
}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    fail "neither sha256sum nor shasum found to verify ANTT_BIN_SHA256"
  fi
}

# Validate explicit overrides up front (fail closed before doing any network or build work).
if [ -n "${RATTLE_DIR:-}" ]; then
  verify_checkout "$RATTLE_DIR" "$RATTLE_REV" "rattle"
fi
if [ -n "${SVM_ANTT_DIR:-}" ]; then
  verify_checkout "$SVM_ANTT_DIR" "$SVM_ANTT_REV" "svm-antt"
fi

RUNNER_BIN=""
BIN_PROVENANCE=""
if [ -n "${ANTT_BIN:-}" ] && [ -f "$ANTT_BIN" ] && [ -x "$ANTT_BIN" ]; then
  RUNNER_BIN="$(cd -P "$(dirname "$ANTT_BIN")" && pwd -P)/$(basename "$ANTT_BIN")"
  if [ -n "${ANTT_BIN_SHA256:-}" ]; then
    ACTUAL_SHA="$(sha256_file "$RUNNER_BIN")"
    [ "$ACTUAL_SHA" = "$ANTT_BIN_SHA256" ] || fail "ANTT_BIN SHA-256 mismatch: expected $ANTT_BIN_SHA256, got $ACTUAL_SHA"
    BIN_PROVENANCE="sha256-verified"
    printf 'antt-check: using SHA-256-verified checker %s (%s)\n' "$RUNNER_BIN" "$ACTUAL_SHA"
  else
    BIN_PROVENANCE="unverified-override"
    printf 'antt-check: WARNING using prebuilt override %s (binary provenance NOT verified against rattle %s)\n' "$RUNNER_BIN" "${RATTLE_REV:0:12}" >&2
  fi
fi

# Canonicalize WORK so source-built binaries stay reachable after cd "$PROJ".
mkdir -p "$WORK"
WORK="$(cd -P "$WORK" && pwd -P)"

RATTLE_TARGET="$WORK/rattle-src/rattle"
SVM_TARGET="$WORK/svm-antt"

if [ -n "${RATTLE_DIR:-}" ] || [ -n "${SVM_ANTT_DIR:-}" ]; then
  STAGE_SRC="$(mktemp -d)"
  mkdir -p "$STAGE_SRC/rattle-src"
fi

if [ -n "${RATTLE_DIR:-}" ]; then
  RATTLE_TARGET="$STAGE_SRC/rattle-src/rattle"
  mkdir -p "$RATTLE_TARGET"
  git -C "$RATTLE_DIR" archive "$RATTLE_REV" | tar -x -C "$RATTLE_TARGET"
else
  mkdir -p "$WORK/rattle-src"
  fetch_pinned "$RATTLE_REPO" "$RATTLE_REV" "$RATTLE_TARGET" "rattle"
  if [ -n "$STAGE_SRC" ]; then
    RATTLE_TARGET="$STAGE_SRC/rattle-src/rattle"
    mkdir -p "$RATTLE_TARGET"
    git -C "$WORK/rattle-src/rattle" archive "$RATTLE_REV" | tar -x -C "$RATTLE_TARGET"
  fi
fi

if [ -n "${SVM_ANTT_DIR:-}" ]; then
  SVM_TARGET="$STAGE_SRC/svm-antt"
  mkdir -p "$SVM_TARGET"
  git -C "$SVM_ANTT_DIR" archive "$SVM_ANTT_REV" | tar -x -C "$SVM_TARGET"
else
  fetch_pinned "$SVM_ANTT_REPO" "$SVM_ANTT_REV" "$SVM_TARGET" "svm-antt"
  if [ -n "$STAGE_SRC" ]; then
    SVM_TARGET="$STAGE_SRC/svm-antt"
    mkdir -p "$SVM_TARGET"
    git -C "$WORK/svm-antt" archive "$SVM_ANTT_REV" | tar -x -C "$SVM_TARGET"
  fi
fi

# Verify all nine local .antt modules exist before building or invoking the checker.
for mod in "${MODULES[@]}"; do
  [ -f "$ANTT_SRC_DIR/$mod.antt" ] || fail "missing module: $ANTT_SRC_DIR/$mod.antt"
done

BUILT_BIN="$RATTLE_TARGET/antt/target/release/antt"
if [ -z "$RUNNER_BIN" ]; then
  command -v cargo >/dev/null 2>&1 || fail "cargo not found and no executable ANTT_BIN file provided"
  printf 'antt-check: building antt from anthropics/rattle %s\n' "${RATTLE_REV:0:12}"
  (cd "$RATTLE_TARGET/antt" && cargo build --locked --release -p antt -p antt-core)
  [ -f "$BUILT_BIN" ] && [ -x "$BUILT_BIN" ] || fail "expected built binary missing: $BUILT_BIN"
  if [ -n "${ANTT_CACHE_BIN:-}" ]; then
    [ ! -d "$ANTT_CACHE_BIN" ] || fail "ANTT_CACHE_BIN must not be a directory: $ANTT_CACHE_BIN"
    cache_dir="$(dirname "$ANTT_CACHE_BIN")"
    mkdir -p "$cache_dir"
    tmp_bin="$(mktemp "$cache_dir/.antt.XXXXXX")"
    cp "$BUILT_BIN" "$tmp_bin"
    chmod +x "$tmp_bin"
    mv "$tmp_bin" "$ANTT_CACHE_BIN"
    tmp_bin=""
    RUNNER_BIN="$(cd -P "$cache_dir" && pwd -P)/$(basename "$ANTT_CACHE_BIN")"
  else
    RUNNER_BIN="$BUILT_BIN"
  fi
  BUILT_SHA="$(sha256_file "$RUNNER_BIN")"
  BIN_PROVENANCE="source-built"
  printf 'antt-check: built checker SHA-256 %s\n' "$BUILT_SHA"
fi

PROJ="$(mktemp -d)"
mkdir -p "$PROJ/src"

: > "$PROJ/src/Lib.antt"
for mod in "${MODULES[@]}"; do
  cp "$ANTT_SRC_DIR/$mod.antt" "$PROJ/src/$mod.antt"
  printf 'pub mod %s\n' "$mod" >> "$PROJ/src/Lib.antt"
done

STD_DIR="$(cd -P "$RATTLE_TARGET/antt/lib" && pwd -P)"
NATIVE_DIR="$(cd -P "$RATTLE_TARGET/antt/lib/native" && pwd -P)"
SVM_DIR="$(cd -P "$SVM_TARGET" && pwd -P)"

node -e '
const fs = require("node:fs");
const [out, std, native, svm] = process.argv.slice(1);
fs.writeFileSync(out, JSON.stringify({
  name: "perpup",
  mounts: { std, native, svm },
  "native-extensions": ["nat"],
}, null, 2) + "\n");
' "$PROJ/antt-project.json" "$STD_DIR" "$NATIVE_DIR" "$SVM_DIR"

set +e
OUTPUT="$(cd "$PROJ" && TERM=dumb NO_COLOR=1 "$RUNNER_BIN" check --no-cache src 2>&1)"
STATUS=$?
set -e
printf '%s\n' "$OUTPUT"

[ "$STATUS" -eq 0 ] || fail "antt check exited with status $STATUS"
[ -n "${OUTPUT//[[:space:]]/}" ] || fail "antt check produced no output"
# ANTT_OUTPUT_VALIDATOR_START
printf '%s\n' "$OUTPUT" | node -e '
const fs = require("node:fs");
const expected = Number(process.argv[1]);
const expectedModules = process.argv.slice(2);
const raw = fs.readFileSync(0, "utf8");
const output = raw.replace(/\x1b\[[0-9;]*[A-Za-z]/g, "");
const bad = [
  /\b[1-9]\d*\s+(?:rejected|rejections?|errors?|holes?|with\s+holes?)\b/i,
  /\b(?:rejected|rejections?|errors?|holes?)\s*[:=]\s*[1-9]\d*\b/i,
  /\baccepted:with-holes\b/i,
  /\brefused\b/i,
  /(?:^|[\s\[])ERROR(?:\b|\])/,
  /\bError:/i,
];
for (const pattern of bad) {
  if (pattern.test(output)) {
    console.error(`antt-check: checker output matched failure pattern ${pattern}`);
    process.exit(1);
  }
}
const allModules = [...expectedModules, "Lib"];
let moduleSum = 0;
for (const mod of allModules) {
  const re = new RegExp(`^src/${mod}\\.antt:\\s+(\\d+)\\s+declaration\\(s\\)\\s+admitted,\\s+0\\s+rejected,\\s+0\\s+with\\s+holes$`, "m");
  const m = output.match(re);
  if (!m) {
    console.error(`antt-check: missing clean admission line for src/${mod}.antt`);
    process.exit(1);
  }
  moduleSum += Number(m[1]);
}
const summaryRe = /^antt-project\.json:\s+1\s+library\s+checked\s+together:\s+(\d+)\s+module\(s\),\s+(\d+)\s+declaration\(s\)\s+admitted,\s+0\s+not,\s+in\s+[0-9.]+\s+s$/m;
const summary = output.match(summaryRe);
if (!summary) {
  console.error("antt-check: missing exact library summary line");
  process.exit(1);
}
const modCount = Number(summary[1]);
const declCount = Number(summary[2]);
if (modCount !== allModules.length) {
  console.error(`antt-check: expected ${allModules.length} modules in summary, saw ${modCount}`);
  process.exit(1);
}
if (moduleSum !== declCount) {
  console.error(`antt-check: per-module sum (${moduleSum}) does not match summary count (${declCount})`);
  process.exit(1);
}
if (declCount !== expected) {
  console.error(`antt-check: expected exactly ${expected} checked declarations in summary, saw ${declCount}`);
  process.exit(1);
}
' "$EXPECTED_DECLS" "${MODULES[@]}"
# ANTT_OUTPUT_VALIDATOR_END
case "$BIN_PROVENANCE" in
  source-built)
    printf 'antt-check: ok (%d modules checked with binary built from rattle %s, svm-antt %s)\n' "${#MODULES[@]}" "${RATTLE_REV:0:12}" "${SVM_ANTT_REV:0:12}"
    ;;
  sha256-verified)
    printf 'antt-check: ok (%d modules checked with SHA-256-verified binary for rattle %s, svm-antt %s)\n' "${#MODULES[@]}" "${RATTLE_REV:0:12}" "${SVM_ANTT_REV:0:12}"
    ;;
  *)
    printf 'antt-check: ok (%d modules checked with UNVERIFIED ANTT_BIN override; source pin rattle %s, svm-antt %s)\n' "${#MODULES[@]}" "${RATTLE_REV:0:12}" "${SVM_ANTT_REV:0:12}"
    ;;
esac
