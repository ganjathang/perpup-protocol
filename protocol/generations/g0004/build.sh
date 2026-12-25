#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh [--dry-run] <work directory outside the repository>
# Builds the pinned Core and OracleAdapter and our matcher, Register, Curve, Wrapper and Verifier with certification, checks the Lean interface and all proofs
# and compares the tables it writes with the ones the client and the harness use. Core and OracleAdapter must have the
# hashes of harness/pinned.json.
# Writes outside this folder: the upstream checkout, a Lean toolchain if none is on PATH and the build files in the
# work directory, and the programs with their certification logs in protocol/.build/generations/g0004/components/.
set -euo pipefail

dry=0
if [[ "${1:-}" == --dry-run ]]; then dry=1; shift; fi
if [[ $# != 1 || -z "$1" ]]; then
  echo 'usage: build.sh [--dry-run] <work directory outside the repository>' >&2
  exit 2
fi
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
protocol="$(cd "$here/../.." && pwd -P)"
repo="$(dirname "$protocol")"
work="$(node - "$1" <<'NODE'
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
generation="$(node "$protocol/read-pin.mjs" next.generation)"
if [[ "$generation" != g0004 ]]; then
  echo "the next line of upstream-pins.json is for $generation" >&2
  exit 1
fi
read_commit percolator_pin next.percolatorLean
read_commit svm_pin next.leanSvm
read_commit lean_pin next.toolchain.leanCommit
read_version lean_version next.toolchain.lean
upstream="$work/percolator-lean"
svm="$upstream/.lake/packages/lean-svm"
out="$protocol/.build/generations/g0004/components"
stage="$work/draft-stage.XXXXXX"
interface="$here/sources/interface"
fixtures="$here/client/fixtures"
matcher="$here/sources/matcher"
proofs="$here/sources/proofs"
# The reasoning about single steps of the released line, which the graduation's proofs use as it is.
steps="$here/../g0003/sources/tools/proofs/Steps.lean"
check_proofs="$here/../g0003/sources/tools/check_proofs.py"
rebuild="$repo/tools/verify/rebuild.mjs"

run() {
  printf ' +'; printf ' %q' "$@"; printf '\n'
  if (( ! dry )); then "$@"; fi
}

# Use the release rebuild's archive digests.
toolchain_archive() {
  node --input-type=module - "$rebuild" <<'NODE'
import {pathToFileURL} from 'node:url';
const {TOOLCHAINS} = await import(pathToFileURL(process.argv[2]).href);
const toolchain = TOOLCHAINS[`${process.platform}-${process.arch}`];
if (!toolchain) throw new Error('put the pinned Lean toolchain on PATH');
console.log(toolchain.asset, toolchain.sha256);
NODE
}

lean_is_pinned() {
  [[ "$(lean --version 2>/dev/null)" == *"commit $lean_pin,"* ]]
}
if (( dry )); then
  printf 'Use Lean %s at %s from PATH or install its SHA-256-checked archive in %s/toolchain.\n' "$lean_version" "$lean_pin" "$work"
elif ! lean_is_pinned; then
  if [[ ! -x "$work/toolchain/bin/lean" ]]; then
    toolchain="$(toolchain_archive)"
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

# The modules of upstream and lean-svm that our Lean files import.
imports="$(sed -nE 's/^import ((Percolator|LeanSVM)\..*)/\1/p' "$interface"/PerpUpG0004/*.lean "$matcher"/PerpUpG0004/Matcher/*.lean \
  "$matcher"/proofs/*.lean "$here"/sources/{wrapper,verifier,register,curve}/PerpUpG0004/*/*.lean "$here"/sources/{register,curve}/proofs/*.lean \
  "$proofs"/*.lean "$steps" "$here"/../g0003/sources/tools/proofs/*.lean "$interface"/*.lean | sort -u | tr '\n' ' ')"
# shellcheck disable=SC2086
run lake_upstream build lean-svm:lean-svm LeanSVM $imports
if (( ! dry )); then
  stage="$(mktemp -d "$stage")"
  trap 'rm -rf -- "$stage"' EXIT
fi
run mkdir -p "$stage/components" "$stage/interface/PerpUpG0004" "$stage/matcher/PerpUpG0004/Matcher"
lean_path="$upstream/.lake/build/lib/lean:$svm/.lake/build/lib/lean"
compile() (
  cd "$upstream"
  export LEAN_PATH="$lean_path"
  "$svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$stage/components/$3" --certify 2>&1 | tee "$stage/components/${3%.so}.log"
  grep -q 'refinement   : CERTIFIED' "$stage/components/${3%.so}.log"
)
run compile Percolator.Core.Program Percolator.Core.program percolator.so
run compile Percolator.Oracle.Impl.Adapter Percolator.Oracle.Adapter.entrypoint oracle_adapter.so

# The matcher, each module after those it imports.
matcher_path="$stage/matcher:$lean_path"
for module in Policy Layout Program; do
  run env LEAN_PATH="$matcher_path" lean -DwarningAsError=true -R "$matcher" \
    -o "$stage/matcher/PerpUpG0004/Matcher/$module.olean" "$matcher/PerpUpG0004/Matcher/$module.lean"
done
compile_matcher() (
  lean_path="$matcher_path"
  compile PerpUpG0004.Matcher.Program PerpUpG0004.Matcher.entry matcher.so
)
run compile_matcher
for module in MatcherSpec MatcherCurve MatcherQuote MatcherHandler MatcherProps; do
  run env LEAN_PATH="$matcher_path" lean -DwarningAsError=true -R "$matcher/proofs" \
    -o "$stage/matcher/$module.olean" "$matcher/proofs/$module.lean"
done

# The Register, the Curve, the Wrapper and the Verifier with the draft identities and one copy of both policies, and the proofs about them.
programs="$stage/programs"
programs_path="$programs:$lean_path"
run mkdir -p "$programs/PerpUpG0004/"{Matcher,Register,Curve,Wrapper,Verifier}
run node "$here/sources/generate.mjs" "$programs" "$programs" "$programs" "$programs"
run cp "$matcher/PerpUpG0004/Matcher/Policy.lean" "$programs/PerpUpG0004/Matcher/"
run cp "$here/sources/wrapper/PerpUpG0004/Wrapper/"*.lean "$programs/PerpUpG0004/Wrapper/"
run cp "$here/sources/verifier/PerpUpG0004/Verifier/"*.lean "$programs/PerpUpG0004/Verifier/"
run cp "$here/sources/register/PerpUpG0004/Register/"*.lean "$programs/PerpUpG0004/Register/"
run cp "$here/sources/curve/PerpUpG0004/Curve/"*.lean "$programs/PerpUpG0004/Curve/"
run cp "$steps" "$proofs/"*.lean "$programs/PerpUpG0004/"
module_of() {
  run env LEAN_PATH="$programs_path" lean -DwarningAsError=true -R "$programs" \
    -o "$programs/PerpUpG0004/$1.olean" "$programs/PerpUpG0004/$1.lean"
}
for module in Matcher/Policy Policy Register/{Layout,Ids,Support,Governance,Release,Market,Program} \
  Curve/{Layout,Ids,Support,Token,Open,Trade,Reset,Sweep,Handover,Finalize,Program} Wrapper/{Layout,Ids,Support,Reserve,Create,Calls,Graduate} \
  Wrapper/{LpLayout,LpMath,LpRules,LpSupport,LpRecords,LpCalls,LpMarket,LpFees,LpRequest,LpExecute,LpSettle,LpCollect,LpDispatch,Program} \
  Verifier/{Layout,Ids,Support,Release,Evidence,Market,Components,Pool,Graduation,Operating,Program}; do
  module_of "$module"
done
compile_program() (
  lean_path="$programs_path"
  compile "PerpUpG0004.$1.Program" "PerpUpG0004.$1.entrypoint" "$2"
)
run compile_program Register register.so
run compile_program Curve curve.so
run compile_program Wrapper wrapper.so
run compile_program Verifier verifier.so
# Every theorem with its axioms: the released checker reads the file, so it runs on the staged copy.
prove() {
  module_of "$1"
  run env LEAN_PATH="$programs_path" python3 -B "$check_proofs" "$programs/PerpUpG0004/$1.lean"
}
module_of Steps
for module in GraduationSpec VerifierProofs LayoutProof EmptiedProofs; do prove "$module"; done

# The Register and the Curve: the released line's proofs, checking this line's sources. They import its reasoning about
# payments and orders under its own names.
run mkdir -p "$programs/PerpUpG0003"
for module in Steps Payment Orders; do
  run cp "$here/../g0003/sources/tools/proofs/$module.lean" "$programs/PerpUpG0003/"
  run env LEAN_PATH="$programs_path" lean -DwarningAsError=true -R "$programs" \
    -o "$programs/PerpUpG0003/$module.olean" "$programs/PerpUpG0003/$module.lean"
done
# What the calls of a graduation and of a reservation leave untouched: these use the same reasoning.
for module in GraduationProofs CallFrame CallRules GraduationMoney ReservationProofs EntryProofs; do prove "$module"; done
run cp "$here/sources/register/proofs/"*.lean "$here/sources/curve/proofs/"*.lean "$programs/PerpUpG0004/"
for module in Register{Model,Steps,Handlers,Commit,Refines,Checks,Emptied} Curve{Model,Handlers,Checks}; do prove "$module"; done
prove HandoverMoney

# The pool accounting. Its model compares with the released Feed's rule and with the decision table.
lp_table() { node "$proofs/table.mjs" >"$programs/PerpUpG0004/Wrapper/LpTable.lean"; }
run lp_table
run mkdir -p "$programs/PerpUpG0003/Feed"
run cp "$here/../g0003/sources/feed/PerpUpG0003/Feed/Math.lean" "$programs/PerpUpG0003/Feed/"
run env LEAN_PATH="$programs_path" lean -DwarningAsError=true -R "$programs" \
  -o "$programs/PerpUpG0003/Feed/Math.olean" "$programs/PerpUpG0003/Feed/Math.lean"
module_of Wrapper/LpTable
for module in LpModel LpDecision LpPots LpRuns LpEmptied LpSteps LpCollected LpCollectChecks LpFeeCalls LpFeesSettled LpFeeChecks LpCreated LpCohortCalls LpCohortStages LpCohortSettled LpCohortChecks; do prove "$module"; done
prove MintProofs

# Wrappers with one line changed, which the harness expects to be refused.
fault_build() (
  directory="$stage/faults/$1"
  mkdir -p "$directory/PerpUpG0004"
  cp -R "$programs/PerpUpG0004/." "$directory/PerpUpG0004/"
  modules="$(node "$here/sources/testing/faults.mjs" "$1" "$directory/PerpUpG0004/Wrapper")"
  export LEAN_PATH="$directory:$lean_path"
  for module in $modules; do
    lean -R "$directory" -o "$directory/PerpUpG0004/Wrapper/$module.olean" "$directory/PerpUpG0004/Wrapper/$module.lean"
  done
  cd "$upstream"
  "$svm/.lake/build/bin/lean-svm" build PerpUpG0004.Wrapper.Program PerpUpG0004.Wrapper.entrypoint \
    -o "$stage/components/faults/fault_$1.so" >"$directory/build.log"
)
run mkdir -p "$stage/components/faults"
for fault in $(node "$here/sources/testing/faults.mjs"); do
  run fault_build "$fault"
done

# Each module after those it imports.
for module in Meta Core OracleAdapter Token Bytes EmitTables CoreProofs OracleAdapterProofs; do
  run env LEAN_PATH="$stage/interface:$lean_path" lean -DwarningAsError=true -R "$interface" \
    -o "$stage/interface/PerpUpG0004/$module.olean" "$interface/PerpUpG0004/$module.lean"
done
# `Emit.lean` writes the tables and calls; `Decode.lean` reads the recorded accounts with upstream's decoders.
written() {
  local source="$1" fixture="$2"
  LEAN_PATH="$stage/interface:$lean_path" PERPUP_KEYS="$fixtures/keys.json" PERPUP_ACCOUNTS="$fixtures/accounts.json" \
    lean -R "$interface" "$interface/$source" >"$stage/$fixture"
  if ! cmp -s "$stage/$fixture" "$fixtures/$fixture"; then
    cp "$stage/$fixture" "$work/$fixture"
    echo "client/fixtures/$fixture differs from what Lean writes now, see $work/$fixture" >&2
    exit 1
  fi
}
run written Emit.lean lean.json
run written Decode.lean decoded.json

# The pin names the programs that it gives.
pinned() {
  node - "$here/harness/pinned.json" "$stage/components" "$percolator_pin" "$svm_pin" <<'NODE'
const fs = require('node:fs');
const crypto = require('node:crypto');
const [, , file, directory, percolatorLean, leanSvm] = process.argv;
const manifest = JSON.parse(fs.readFileSync(file, 'utf8'));
const refuse = reason => {
  console.error(`harness/pinned.json: ${reason}`);
  process.exit(1);
};
for (const [key, revision] of Object.entries({percolatorLean, leanSvm})) {
  if (manifest[key] !== revision) refuse(`${key} is ${manifest[key]}, the pin has ${revision}`);
}
for (const name of ['percolator.so', 'oracle_adapter.so']) {
  const digest = manifest.sha256?.[name];
  if (!digest) refuse(`no sha256 for ${name}`);
  const built = crypto.createHash('sha256').update(fs.readFileSync(`${directory}/${name}`)).digest('hex');
  if (built !== digest) refuse(`${name} has sha256 ${built}, recorded is ${digest}`);
}
NODE
}
run pinned

run verify_checkout "$upstream" "$percolator_pin" percolator-lean
run verify_checkout "$svm" "$svm_pin" lean-svm
run verify_lake_packages "$upstream"
run mkdir -p "$out/faults"
if (( dry )); then
  printf ' + copy %s/*.so and *.log to %s/\n' "$stage/components" "$out"
else
  run cp "$stage/components/"*.so "$stage/components/"*.log "$out/"
  run cp "$stage/components/faults/"*.so "$out/faults/"
fi
