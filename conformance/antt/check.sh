#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Reproducible runner for the PerpUp AnTT model and fixture checks (Reopen + Generation 1 CollectLocked).
# Fetches pinned upstream commits of anthropics/rattle and aeyakovenko/svm-antt, arranges them in the exact
# relative layout svm-antt's unmodified antt-project.json expects, builds `antt` if needed, and runs
# `antt check --no-cache src` in a disposable project directory.
#
# Optional environment variables:
#   ANTT_WORK_DIR   Working directory for upstream checkouts/build (default: protocol/.build/antt-check)
#   ANTT_BIN        Path to an `antt` binary; when it is an executable regular file, skips building from source
#   ANTT_CACHE_BIN  Destination path to atomically save the built `antt` binary (for CI caching)
#   RATTLE_DIR      Existing clean anthropics/rattle checkout at RATTLE_REV (read-only)
#   SVM_ANTT_DIR    Existing clean aeyakovenko/svm-antt checkout at SVM_ANTT_REV (read-only)
set -euo pipefail

ROOT="$(cd -P "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)"
ANTT_SRC_DIR="$ROOT/conformance/antt"
WORK="${ANTT_WORK_DIR:-$ROOT/protocol/.build/antt-check}"

RATTLE_REPO="https://github.com/anthropics/rattle.git"
RATTLE_REV="3237c1496bb7566637d2bacf51c67d8c984d4e56"
SVM_ANTT_REPO="https://github.com/aeyakovenko/svm-antt.git"
SVM_ANTT_REV="c2e6cc17554550dbc2bcf3d65459b849867623d9"
EXPECTED_DECLS=173
MODULES=(ReopenModel ReopenSuccess ReopenRefusal CollectModel CollectFixtures)

tmp_bin=""
PROJ=""
cleanup() {
  if [ -n "$tmp_bin" ]; then rm -f "$tmp_bin"; fi
  if [ -n "$PROJ" ]; then rm -rf "$PROJ"; fi
}
trap cleanup EXIT

fail() {
  printf 'antt-check: %s\n' "$*" >&2
  exit 1
}

physical_dir() {
  if [ -d "$1" ]; then
    (cd -P "$1" && pwd -P)
  else
    printf ''
  fi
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
  rm -rf "$dest"
  mkdir -p "$dest"
  git -C "$dest" init -q
  git -C "$dest" remote add origin "$repo"
  git -C "$dest" fetch -q --depth 1 origin "$rev"
  git -C "$dest" checkout -q --detach FETCH_HEAD
  verify_checkout "$dest" "$rev" "$label"
}

RATTLE_TARGET="$WORK/rattle-src/rattle"
SVM_TARGET="$WORK/svm-antt"
mkdir -p "$WORK/rattle-src"

# Validate explicit overrides up front (fail closed before doing any network or build work).
if [ -n "${RATTLE_DIR:-}" ]; then
  verify_checkout "$RATTLE_DIR" "$RATTLE_REV" "rattle"
fi
if [ -n "${SVM_ANTT_DIR:-}" ]; then
  verify_checkout "$SVM_ANTT_DIR" "$SVM_ANTT_REV" "svm-antt"
fi

if [ -n "${RATTLE_DIR:-}" ]; then
  src_real="$(physical_dir "$RATTLE_DIR")"
  dst_real="$(physical_dir "$RATTLE_TARGET")"
  if [ "$src_real" != "$dst_real" ]; then
    rm -rf "$RATTLE_TARGET"
    mkdir -p "$RATTLE_TARGET"
    git -C "$RATTLE_DIR" archive "$RATTLE_REV" | tar -x -C "$RATTLE_TARGET"
  fi
else
  fetch_pinned "$RATTLE_REPO" "$RATTLE_REV" "$RATTLE_TARGET" "rattle"
fi

if [ -n "${SVM_ANTT_DIR:-}" ]; then
  src_real="$(physical_dir "$SVM_ANTT_DIR")"
  dst_real="$(physical_dir "$SVM_TARGET")"
  if [ "$src_real" != "$dst_real" ]; then
    rm -rf "$SVM_TARGET"
    mkdir -p "$SVM_TARGET"
    git -C "$SVM_ANTT_DIR" archive "$SVM_ANTT_REV" | tar -x -C "$SVM_TARGET"
  fi
else
  fetch_pinned "$SVM_ANTT_REPO" "$SVM_ANTT_REV" "$SVM_TARGET" "svm-antt"
fi

# Verify all five local .antt modules exist before building or invoking the checker.
for mod in "${MODULES[@]}"; do
  [ -f "$ANTT_SRC_DIR/$mod.antt" ] || fail "missing module: $ANTT_SRC_DIR/$mod.antt"
done

BUILT_BIN="$RATTLE_TARGET/antt/target/release/antt"
RUNNER_BIN=""
if [ -n "${ANTT_BIN:-}" ] && [ -f "$ANTT_BIN" ] && [ -x "$ANTT_BIN" ]; then
  RUNNER_BIN="$(cd -P "$(dirname "$ANTT_BIN")" && pwd -P)/$(basename "$ANTT_BIN")"
  printf 'antt-check: using prebuilt checker %s\n' "$RUNNER_BIN"
else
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
printf '%s\n' "$OUTPUT" | node -e '
const fs = require("node:fs");
const expected = Number(process.argv[1]);
const raw = fs.readFileSync(0, "utf8");
const output = raw.replace(/\x1b\[[0-9;]*[A-Za-z]/g, "");
const bad = [
  /\b[1-9]\d*\s+(?:rejected|rejections?|errors?|holes?)\b/i,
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
const counts = [...output.matchAll(/\b(\d+)\s+(?:declarations?|accepted)\b/gi)].map(m => Number(m[1]));
const maxCount = counts.length ? Math.max(...counts) : 0;
if (maxCount < expected) {
  console.error(`antt-check: expected at least ${expected} checked declarations in output, saw ${maxCount}`);
  process.exit(1);
}
' "$EXPECTED_DECLS"
printf 'antt-check: ok (%d modules checked at rattle %s, svm-antt %s)\n' "${#MODULES[@]}" "${RATTLE_REV:0:12}" "${SVM_ANTT_REV:0:12}"
