#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh [--dry-run] draft|proofs <work directory outside the repository>
set -euo pipefail

dry=0
if [[ "${1:-}" == --dry-run ]]; then dry=1; shift; fi
if [[ $# != 2 || ( "$1" != draft && "$1" != proofs ) || -z "$2" ]]; then
  echo 'usage: build.sh [--dry-run] draft|proofs <work directory outside the repository>' >&2
  exit 2
fi
mode="$1"
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
protocol="$(cd "$here/../.." && pwd -P)"
repo="$(dirname "$protocol")"
work="$(node - "$2" <<'NODE'
const {existsSync, realpathSync} = require('node:fs');
const {basename, dirname, join, resolve} = require('node:path');
const physical = path => existsSync(path) ? realpathSync(path) : join(physical(dirname(path)), basename(path));
console.log(physical(resolve(process.argv[2])));
NODE
)"
if [[ "$work/" == "$repo/"* ]]; then
  echo 'the work directory must be outside the repository' >&2
  exit 2
fi
if (( ! dry )); then
  mkdir -p "$work"
fi
# shellcheck source=../../pins.sh
source "$protocol/pins.sh"
# shellcheck source=../verify-checkout.sh
source "$protocol/generations/verify-checkout.sh"
percolator_pin='' svm_pin='' lean_pin='' lean_version=''
read_commit percolator_pin released.g0003.percolatorLean
read_commit svm_pin released.g0003.leanSvm
read_commit lean_pin released.g0003.toolchain.leanCommit
read_version lean_version released.g0003.toolchain.lean
upstream="$work/percolator-lean"
svm="$upstream/.lake/packages/lean-svm"
out="$protocol/.build/generations/g0003"
stage="$work/draft-stage.XXXXXX"
rebuild="$repo/tools/verify/rebuild.mjs"

run() {
  printf ' +'; printf ' %q' "$@"; printf '\n'
  if (( ! dry )); then "$@"; fi
}

# Use the release rebuild's archive digests and upstream module names.
rebuild_data() {
  node --input-type=module - "$rebuild" "$@" <<'NODE'
import {pathToFileURL} from 'node:url';
const {TOOLCHAINS, UPSTREAM} = await import(pathToFileURL(process.argv[2]).href);
if (process.argv[3] === 'toolchain') {
  const toolchain = TOOLCHAINS[`${process.platform}-${process.arch}`];
  if (!toolchain) throw new Error('put the pinned Lean toolchain on PATH');
  console.log(toolchain.asset, toolchain.sha256);
} else {
  for (const {module, entry, file} of Object.values(UPSTREAM)) console.log(module, entry, file);
}
NODE
}

lean_is_pinned() {
  [[ "$(lean --version 2>/dev/null)" == *"commit $lean_pin,"* ]]
}
if (( dry )); then
  printf 'Use Lean %s at %s from PATH or install its SHA-256-checked archive in %s/toolchain.\n' "$lean_version" "$lean_pin" "$work"
elif ! lean_is_pinned; then
  if [[ ! -x "$work/toolchain/bin/lean" ]]; then
    toolchain="$(rebuild_data toolchain)"
    read -r asset digest <<<"$toolchain"
    install="$(mktemp -d "$work/lean-install.XXXXXX")"
    trap 'rm -rf -- "$install"' EXIT
    name="lean-$lean_version-$asset.tar.zst"
    run curl --retry 3 -fsSL "https://github.com/leanprover/lean4/releases/download/v$lean_version/$name" -o "$install/$name"
    [[ "$(shasum -a 256 "$install/$name" | cut -d' ' -f1)" == "$digest" ]] || { echo "$name does not match the pinned SHA-256" >&2; exit 1; }
    run mkdir "$install/toolchain"
    run tar --zstd -xf "$install/$name" --strip-components=1 -C "$install/toolchain"
    run mv "$install/toolchain" "$work/toolchain"
    rm -rf -- "$install"
    trap - EXIT
  fi
  export PATH="$work/toolchain/bin:$PATH"
  lean_is_pinned || { echo "wrong Lean toolchain: expected commit $lean_pin" >&2; exit 1; }
fi

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ ! -e "$upstream" ]]; then
  checkout="$work/percolator-lean.XXXXXX"
  if (( ! dry )); then
    checkout="$(mktemp -d "$checkout")"
    trap 'rm -rf -- "$checkout"' EXIT
  fi
  run git -C "$checkout" init -q
  run git -C "$checkout" fetch -q --depth 1 https://github.com/aeyakovenko/percolator-lean.git "$percolator_pin"
  run git -C "$checkout" checkout -q --detach FETCH_HEAD
  run mv "$checkout" "$upstream"
  trap - EXIT
fi
run verify_checkout "$upstream" "$percolator_pin" percolator-lean
lake_upstream() (
  cd "$upstream"
  lake "$@"
)
if [[ -d "$svm/.git" ]]; then
  run verify_checkout "$svm" "$svm_pin" lean-svm
fi
run lake_upstream env true
run verify_checkout "$svm" "$svm_pin" lean-svm
run verify_lake_packages "$upstream"

if [[ "$mode" == proofs ]]; then
  # The trader check imports these modules and audits axioms from each separately.
  run lake_upstream build LeanSVM LeanSVM.Math LeanSVM.Verify.{DslArith,Memory,Specs} \
    Percolator.Core.Proofs.{LiquidateDslModes,LiquidateDslMode1,LiquidateDslHealthyReject,LiquidateDslNV,LiquidateDslNVFixRej,RiskInstances,WindDown,TradeOps,Withdraw} \
    Percolator.Verify.{AbstractKernelSpecs,PromiseCoreCranksFwd,PromiseCoreFlatWithdrawFwd}
  run env LEAN_NUM_THREADS=1 bash "$here/proofs/check-all.sh" "$upstream" "$svm"
else
  targets="$(rebuild_data targets)"
  modules=()
  while read -r module entry file; do modules+=("$module"); done <<<"$targets"
  run lake_upstream build lean-svm:lean-svm LeanSVM LeanSVM.Math "${modules[@]}"
  if (( ! dry )); then
    stage="$(mktemp -d "$stage")"
    trap 'rm -rf -- "$stage"' EXIT
  fi
  run mkdir -p "$stage/components"
  compile() (
    cd "$upstream"
    export LEAN_PATH="$upstream/.lake/build/lib/lean:$svm/.lake/build/lib/lean"
    "$svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$stage/components/$3" --certify 2>&1 | tee "$stage/components/${3%.so}.log"
    grep -q 'refinement   : CERTIFIED' "$stage/components/${3%.so}.log"
  )
  while read -r module entry file; do run compile "$module" "$entry" "$file"; done <<<"$targets"
  for program in register feed curve verifier wrapper; do
    run bash "$here/sources/$program/build.sh" "$svm" "$stage/$program" draft
  done
fi

run verify_checkout "$upstream" "$percolator_pin" percolator-lean
run verify_checkout "$svm" "$svm_pin" lean-svm
run verify_lake_packages "$upstream"
if [[ "$mode" == draft ]]; then
  for program in components register feed curve verifier wrapper; do
    run mkdir -p "$out/$program"
    if (( dry )); then
      printf ' + copy %s/*.so to %s/\n' "$stage/$program" "$out/$program"
    else
      run cp "$stage/$program/"*.so "$out/$program/"
    fi
  done
fi
