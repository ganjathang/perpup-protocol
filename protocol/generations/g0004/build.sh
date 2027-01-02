#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: build.sh [--dry-run] [--dev] <work directory outside the repository>
# Builds the pinned Core and OracleAdapter, our matcher, the pool price program, Register, Curve, Wrapper and Verifier and the harness's test
# wallet with certification, checks the Lean interface and all proofs
# and compares the tables it writes with the ones the client and the harness use. Core and OracleAdapter must have the
# hashes of harness/pinned.json.
# What imports nothing unfinished runs at the same time (schedule.mjs); PERPUP_JOBS and PERPUP_MEMORY_MB limit it,
# by default to half the processors and half the memory. --dev does not repeat a step whose inputs are unchanged since
# an earlier --dev run. It is not the release check: that is a run without it, which starts from clean outputs.
# PERPUP_CLUSTER names the entry of sources/clusters.json whose addresses the price program compiles in; mainnet unless
# named. The programs of another cluster go to a folder that carries its name, cluster.log says which it is, and
# client/ beside them is the client with that cluster's addresses.
# With PERPUP_REPLAY=1 the main theorems of every program are then exported and checked again by two kernels, which needs a
# clean nanoda_lib checkout at the pin of ../replay.sh in <work directory>/nanoda.
# Writes outside this folder: the upstream checkout, a Lean toolchain if none is on PATH and the build files in the
# work directory, and the programs with their certification logs in protocol/.build/generations/g0004/components/,
# which the run replaces as a whole. A --dev run writes them to <work directory>/dev-components instead.
set -euo pipefail

dry=0 dev=0
if [[ "${1:-}" == --dry-run ]]; then dry=1; shift; fi
if [[ "${1:-}" == --dev ]]; then dev=1; shift; fi
if [[ $# != 1 || -z "$1" || "$1" == -* ]]; then
  echo 'usage: build.sh [--dry-run] [--dev] <work directory outside the repository>' >&2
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
# shellcheck source=build-lib.sh
source "$here/build-lib.sh"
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
cluster="${PERPUP_CLUSTER:-mainnet}"
# The manifest is checked before anything is built, and so is that the client of the cluster can be delivered.
node "$here/sources/deliver.mjs" --check "$cluster"
suffix=''
if [[ "$cluster" != mainnet ]]; then suffix="-$cluster"; fi
out="$protocol/.build/generations/g0004/components$suffix"
if (( dev )); then out="$work/dev-components$suffix"; fi
stage="$work/draft-stage.XXXXXX"
interface="$here/sources/interface"
fixtures="$here/client/fixtures"
matcher="$here/sources/matcher"
price="$here/sources/price"
proofs="$here/sources/proofs"
# The reasoning about single steps: the released line's file, adapted to the runtime of this pin.
steps="$proofs/Steps.lean"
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
  "$price"/PerpUpG0004/Price/*.lean "$price"/proofs/*.lean "$matcher"/proofs/*.lean "$here"/sources/{wrapper,verifier,register,curve}/PerpUpG0004/*/*.lean "$here"/sources/{register,curve}/proofs/*.lean \
  "$proofs"/*.lean "$here"/../g0003/sources/tools/proofs/*.lean "$interface"/*.lean | sort -u | tr '\n' ' ')"
# shellcheck disable=SC2086
run lake_upstream build lean-svm:lean-svm LeanSVM $imports
if (( ! dry )); then
  stage="$(mktemp -d "$stage")"
  trap 'rm -rf -- "$stage"' EXIT
fi
run mkdir -p "$stage/components" "$stage/interface/PerpUpG0004" "$stage/matcher/PerpUpG0004/Matcher"
lean_path="$upstream/.lake/build/lib/lean:$svm/.lake/build/lib/lean"
# Each step below that compiles or checks Lean is a job; schedule.mjs runs them after the last one is named.
plan="$stage/plan"
# The proofs that were copied into staging, and the sources that a job compiles or checks.
staged='' compiled='' checked=''
# Peak megabytes of private memory and seconds of a step, rounded up from a measured run (`/usr/bin/time -l`, "peak
# memory footprint"; a certification also starts a second Lean). They only limit and order the jobs.
measured() {
  case "$1" in
    percolator.so) echo '2000 600' ;;
    MatcherQuote) echo '8500 110' ;;
    MatcherProps) echo '5500 25' ;;
    LpFeeChecks) echo '1600 170' ;;
    LpRedeemChecks) echo '1600 75' ;;
    LpRedeemRuns) echo '1600 250' ;;
    LpRequestChecks) echo '1600 100' ;;
    LpRequestRuns) echo '1600 65' ;;
    LpHistoryChecks) echo '2100 85' ;;
    LpLeavingChecks) echo '2100 220' ;;
    LpAskedChecks) echo '2100 40' ;;
    LpFoundedChecks) echo '2100 120' ;;
    LpAssertedChecks) echo '1600 20' ;;
    HandoverJoinedChecks) echo '2100 260' ;;
    LpPayeesChecks) echo '2100 45' ;;
    LpDepositChecks) echo '2100 330' ;;
    MarketUseChecks) echo '2100 120' ;;
    CurveChecks) echo '1600 55' ;;
    PriceReached) echo '5000 35' ;;
    TransferAccepts) echo '2600 70' ;;
    *.so) echo '3000 30' ;; # the other certifications and the faulty programs
    *) echo '1600 5' ;;
  esac
}
# job <name in measured> <LEAN_PATH> <output files> <source> <needed modules> <further inputs> <command...>
job() {
  local cost path="$2" outputs="$3" source="$4" needs="$5" inputs="$6" command
  cost="$(measured "$1")"
  shift 6
  if [[ -n "$outputs" ]]; then compiled+="$source"$'\n'; else checked+="$source"$'\n'; fi
  if (( dry )); then run "$@"; return; fi
  printf -v command ' %q' "$@"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$cost" "$path" "$outputs" "$source" "$needs" "$inputs" "${command# }" >>"$plan"
}
# A module: <LEAN_PATH> <root of the source> <folder of the output> <file without .lean>
module_job() {
  job "${4##*/}" "$1" "$3/$4.olean" "$2/$4.lean" '' '' \
    env LEAN_PATH="$1" lean -DwarningAsError=true -R "$2" -o "$3/$4.olean" "$2/$4.lean"
}
compile() (
  cd "$upstream"
  export LEAN_PATH="$4"
  "$svm/.lake/build/bin/lean-svm" build "$1" "$2" -o "$stage/components/$3" --certify 2>&1 | tee "$stage/components/${3%.so}.log"
  grep -q 'refinement   : CERTIFIED' "$stage/components/${3%.so}.log"
)
# A program with certification: <LEAN_PATH> <module> <entry> <file>
program_job() {
  # lean-svm searches the Lake library of its working directory first.
  job "$4" "$upstream/.lake/build/lib/lean:$1" "$stage/components/$4"$'\x1f'"$stage/components/${4%.so}.log" '' "$2" '' compile "$2" "$3" "$4" "$1"
}
program_job "$lean_path" Percolator.Core.Program Percolator.Core.program percolator.so
program_job "$lean_path" Percolator.OracleAdapter Percolator.Oracle.Adapter.entrypoint oracle_adapter.so

matcher_path="$stage/matcher:$lean_path"
for module in Policy Layout Program; do
  module_job "$matcher_path" "$matcher" "$stage/matcher" "PerpUpG0004/Matcher/$module"
done
program_job "$matcher_path" PerpUpG0004.Matcher.Program PerpUpG0004.Matcher.entry matcher.so
for module in MatcherSpec MatcherCurve MatcherQuote MatcherHandler MatcherProps MatcherCheck MatcherRoom MatcherExample MatcherListed; do
  module_job "$matcher_path" "$matcher/proofs" "$stage/matcher" "$module"
done

# The wallet that is a program: test code of the harness, never deployed.
testing="$here/sources/testing"
run mkdir -p "$stage/testing/PerpUpG0004/Testing"
module_job "$stage/testing:$lean_path" "$testing" "$stage/testing" PerpUpG0004/Testing/Wallet
program_job "$stage/testing:$lean_path" PerpUpG0004.Testing.Wallet PerpUpG0004.Testing.Wallet.entrypoint wallet.so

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
stage_proofs "$programs/PerpUpG0004" "$proofs/"*.lean
module_of() {
  module_job "$programs_path" "$programs" "$programs" "PerpUpG0004/$1"
}
program_modules=() program_imports=''
for module in Matcher/Policy Policy Register/{Layout,Ids,Support,Governance,Release,Market,Program} \
  Curve/{Layout,Ids,Support,Token,Open,Trade,Reset,Sweep,Handover,Finalize,Program} Wrapper/{Layout,Ids,Support,Source,Reserve,Create,Calls,Graduate} \
  Wrapper/{LpLayout,LpMath,LpRules,LpSupport,LpRecords,LpCalls,LpMarket,LpFees,LpRequest,LpExecute} \
  Wrapper/{LpSettle,LpCollect,LpAssert,LpDispatch,Program} \
  Verifier/{Layout,Ids,Support,Release,Evidence,Market,Components,Pool,Graduation,Ended,Program}; do
  module_of "$module"
  program_modules+=("$module")
  program_imports+=" PerpUpG0004.${module//\//.}"
done
program_job "$programs_path" PerpUpG0004.Register.Program PerpUpG0004.Register.entrypoint register.so
program_job "$programs_path" PerpUpG0004.Curve.Program PerpUpG0004.Curve.entrypoint curve.so
program_job "$programs_path" PerpUpG0004.Wrapper.Program PerpUpG0004.Wrapper.entrypoint wrapper.so
program_job "$programs_path" PerpUpG0004.Verifier.Program PerpUpG0004.Verifier.entrypoint verifier.so
# Every theorem with its axioms: the released checker reads the file, so it runs on the staged copy. It compiles the file
# on its own and so does not wait for the module.
prove() {
  module_of "$1"
  job "$1" "$programs_path" '' "$programs/PerpUpG0004/$1.lean" '' "$check_proofs" \
    env LEAN_PATH="$programs_path" python3 -B "$check_proofs" "$programs/PerpUpG0004/$1.lean"
}
for module in Steps GraduationSpec VerifierProofs LayoutProof; do prove "$module"; done

# The Register and the Curve: the released line's proofs, checking this line's sources. They import its reasoning about
# payments and orders under its own names.
run mkdir -p "$programs/PerpUpG0003"
run cp "$steps" "$here/../g0003/sources/tools/proofs/"{Payment,Orders}.lean "$programs/PerpUpG0003/"
for module in Steps Payment Orders; do
  module_job "$programs_path" "$programs" "$programs" "PerpUpG0003/$module"
done
# What the calls of a graduation and of a reservation leave untouched: these use the same reasoning.
for module in GraduationProofs CallFrame CallRules GraduationMoney ReservationProofs EntryProofs EmptiedProofs ResolvedProofs; do prove "$module"; done
# From the state that the loader makes to the premises of the functions.
for module in Loader{Input,Entry,Wrapper,Verifier,Emptied,Resolved,Listed,Register,Curve,WrapperServed,Checks,WalkChecks}; do prove "$module"; done
stage_proofs "$programs/PerpUpG0004" "$here/sources/register/proofs/"*.lean "$here/sources/curve/proofs/"*.lean
for module in Register{Model,Steps,Handlers,Commit,Refines,Checks,Emptied,Operator,Resolved,Proposed,Governed} Curve{Model,Record,Handlers,Checks}; do prove "$module"; done
for module in HandoverMoney HandoverJoined LoaderRegisterJoined LoaderRegisterChecked CurvePhase LoaderCurveJoined \
  FinalizeChecked HandoverChecked LoaderFinalized; do prove "$module"; done

# The pool accounting. Its model compares with the released Feed's rule and with the decision table.
lp_table() { node "$proofs/table.mjs" >"$programs/PerpUpG0004/Wrapper/LpTable.lean"; }
run lp_table
run mkdir -p "$programs/PerpUpG0003/Feed"
run cp "$here/../g0003/sources/feed/PerpUpG0003/Feed/Math.lean" "$programs/PerpUpG0003/Feed/"
module_job "$programs_path" "$programs" "$programs" PerpUpG0003/Feed/Math
module_of Wrapper/LpTable
for module in LpModel LpDecision LpPots LpLoss LpRuns LpEmptied LpSteps LpAccounts LpAddressChecks LpFeeCalls LpFeesSettled \
  LpFeeChecks LpCreated LpPoolBlock LpStages LpFigures LpRedeemSteps LpRedeemed LpExecuteSteps LpReturned LpExecuted \
  LpRedeemValue LpReserve LpRedeemPass LpRedeemChecks LpRedeemRuns LpRequestSteps LpRequested LpRequestChecks LpRequestRuns \
  LpStart LpStored AddressSearch LpPassing LpCancelled LpTerminal LpPayees LpDeposited LpTokens LpDepositSteps \
  LpDepositValue LpPayouts LpAsked LpFeesMet LpKeys LpLeaving LpFounded CallSends LpRefreshed MintProofs LpWithdrawals LpTargets \
  LpTaken LpNamed LpHistorySteps LpHistoryQuiet LpHistory MarketUse MarketClosing LpAsserted LpHistoryChecks \
  LpLeavingChecks LpRefreshedChecks LpAskedChecks LpFoundedChecks LpPayeesChecks LpDepositChecks MarketUseChecks MarketClosingChecks \
  LpAssertedChecks LoaderWrapperJoined LpResolved LoaderWrapperUses CurvePlace CurveOnce \
  CurveTerms CurveTermsChecks VerifierReads VerifierTerms LoaderGraduated LoaderWrapperTaken \
  VerifierAccounts LoaderStarts WrapperNamed WrapperBounds TokenTakes CheckGoes TransferAccepts RequestGoes CancelGoes \
  CancelAccepts LoaderCancelled RecordGoes UserPays AddressGoes RedeemChecks RequestAccepts LoaderAsked CurveKeeps CurveEndKeeps \
  CurveSigned CurvePays CurveBurns CurveRecordGoes CurveGoes LoaderCurveGoes CurveSellGoes CurveSells LoaderCurveSells CurveFair \
  LoaderExample LoaderAskedExample LoaderCurveExample HandoverJoinedChecks SentOrders; do prove "$module"; done
prove LpNoShare
# The pool price program and the proofs about it. Its keys are Mainnet's and no identity of it is frozen.
run mkdir -p "$programs/PerpUpG0004/Price"
run cp "$price/PerpUpG0004/Price/"*.lean "$programs/PerpUpG0004/Price/"
run node "$here/sources/cluster.mjs" lean "$cluster" "$programs/PerpUpG0004/Price/Ids.lean"
for module in Ids Constants Layout Math Concentrated Program; do
  module_of "Price/$module"
  program_modules+=("Price/$module")
  program_imports+=" PerpUpG0004.Price.$module"
done
program_job "$programs_path" PerpUpG0004.Price.Program PerpUpG0004.Price.entry price.so
stage_proofs "$programs/PerpUpG0004" "$price/proofs/"*.lean
for module in Price{Runs,Step,Fields,Sources,Init,Bound,Cap,Word,History,Looks,Samples,Publish,LookOrder,Round,Gap,Reached,Checks,Settled,Concentrated}; do prove "$module"; done

# The window over a history: the one proof about the Matcher and the price program together. Lean takes all of `PerpUpG0004`
# from one folder, so the price modules that it rests on are copied beside the Matcher's.
beside=(Price/{Ids,Constants,Layout,Math,Concentrated,Program} Price{Runs,Step,Fields,Sources,Init,Bound,Cap,Word,History,Looks,Samples,Publish,LookOrder})
copies='' needed=''
for module in "${beside[@]}"; do
  copies+="$stage/matcher/PerpUpG0004/$module.olean"$'\x1f'
  needed+=" PerpUpG0004.${module//\//.}"
done
copy_beside() (
  cd "$programs/PerpUpG0004"
  mkdir -p "$stage/matcher/PerpUpG0004/Price"
  for module in "$@"; do cp "$module.olean" "$stage/matcher/PerpUpG0004/$module.olean"; done
)
job beside "$programs_path" "${copies%$'\x1f'}" '' "${needed# }" '' copy_beside "${beside[@]}"
module_job "$matcher_path" "$matcher/proofs" "$stage/matcher" MatcherLooks
module_job "$matcher_path" "$matcher/proofs" "$stage/matcher" MatcherStatements

# Upstream's statements about calls of Core that the pool's share statements rely on, written out and proved from its theorems.
prove CoreCalls
# The main statements written out in full, with a hash of every definition of the proofs that these statements use.
prove Statements
# definitions <LEAN_PATH> <module>: compares its lines of proof_definitions.tsv with what Lean writes now
definitions() {
  local lines="$stage/$2.definitions"
  LEAN_PATH="$1" lean --run "$interface/Definitions.lean" "$2" >"$lines" || exit 1
  if ! diff <(grep "^$2"$'\t' "$here/proof_definitions.tsv") "$lines" >&2; then
    cp "$lines" "$work/$2.definitions"
    echo "proof_definitions.tsv: a definition under the statements of $2 changed, see $work/$2.definitions" >&2
    exit 1
  fi
}
definitions_job() {
  job "$2.definitions" "$1" "$stage/$2.definitions" "$interface/Definitions.lean" "$2" "$here/proof_definitions.tsv" \
    definitions "$1" "$2"
}
definitions_job "$programs_path" PerpUpG0004.Statements
definitions_job "$matcher_path" MatcherStatements

# Programs with one place changed, Wrappers, Curves, the Matcher and the price program, that the harness expects to be
# refused or caught. Each copies the sources of its program, which are complete by then, and compiles the changed ones
# again. The matcher's modules lie in their own folder, so a Matcher fault is built from there alone.
fault_build() (
  directory="$stage/faults/$1"
  mkdir -p "$directory/PerpUpG0004/"{Matcher,Register,Curve,Wrapper,Verifier,Price}
  if [[ "$(node "$here/sources/testing/faults.mjs" --program "$1")" == Matcher ]]; then
    for module in Policy Layout Program; do
      cp "$stage/matcher/PerpUpG0004/Matcher/$module.olean" "$matcher/PerpUpG0004/Matcher/$module.lean" "$directory/PerpUpG0004/Matcher/"
    done
  else
    for module in $program_list; do
      cp "$programs/PerpUpG0004/$module.lean" "$programs/PerpUpG0004/$module.olean" "$(dirname "$directory/PerpUpG0004/$module")/"
    done
  fi
  modules="$(node "$here/sources/testing/faults.mjs" "$1" "$directory/PerpUpG0004")"
  program="${modules%% *}"
  modules="${modules#* }"
  export LEAN_PATH="$directory:$lean_path"
  for module in $modules; do
    lean -R "$directory" -o "$directory/PerpUpG0004/$program/$module.olean" "$directory/PerpUpG0004/$program/$module.lean"
  done
  cd "$upstream"
  entry=entrypoint
  if [[ "$program" == Price || "$program" == Matcher ]]; then entry=entry; fi
  "$svm/.lake/build/bin/lean-svm" build "PerpUpG0004.$program.Program" "PerpUpG0004.$program.$entry" \
    -o "$stage/components/faults/fault_$1.so" >"$directory/build.log" || { cat "$directory/build.log"; exit 1; }
)
program_list="${program_modules[*]}"
run mkdir -p "$stage/components/faults"
faults="$(fault_list "$here/sources/testing/faults.mjs")"
for fault in $faults; do
  path="$programs_path"
  needs="${program_imports# }"
  if [[ "$(node "$here/sources/testing/faults.mjs" --program "$fault")" == Matcher ]]; then
    path="$matcher_path"
    needs='PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Layout PerpUpG0004.Matcher.Program'
  fi
  job "fault_$fault.so" "$path" "$stage/components/faults/fault_$fault.so" '' "$needs" \
    "$here/sources/testing/faults.mjs" fault_build "$fault"
done

for module in Meta Core OracleAdapter Token Bytes EmitTables CoreProofs OracleAdapterProofs; do
  module_job "$stage/interface:$lean_path" "$interface" "$stage/interface" "PerpUpG0004/$module"
done
# `Emit.lean` writes the tables and calls; `Decode.lean` reads the recorded accounts with upstream's decoders;
# `QuoteVectors.lean` quotes with the matcher's own `compute`, for the client's copy of the rule.
# written <LEAN_PATH> <root of the sources> <file> <fixture>
written() {
  local path="$1" root="$2" source="$3" fixture="$4"
  LEAN_PATH="$path" PERPUP_KEYS="$fixtures/keys.json" PERPUP_ACCOUNTS="$fixtures/accounts.json" \
    lean -R "$root" "$root/$source" >"$stage/$fixture"
  if ! cmp -s "$stage/$fixture" "$fixtures/$fixture"; then
    cp "$stage/$fixture" "$work/$fixture"
    echo "client/fixtures/$fixture differs from what Lean writes now, see $work/$fixture" >&2
    exit 1
  fi
}
# written_job <LEAN_PATH> <root of the sources> <file> <fixture> <needed modules> <further inputs>
written_job() {
  local inputs="$fixtures/$4"
  [[ -z "$6" ]] || inputs="$6"$'\x1f'"$inputs"
  job "$4" "$1" "$stage/$4" "$2/$3" "$5" "$inputs" written "$1" "$2" "$3" "$4"
}
recorded="$fixtures/keys.json"$'\x1f'"$fixtures/accounts.json"
written_job "$stage/interface:$lean_path" "$interface" Emit.lean lean.json '' "$recorded"
written_job "$stage/interface:$lean_path" "$interface" Decode.lean decoded.json '' "$recorded"
written_job "$matcher_path" "$matcher" QuoteVectors.lean quotes.json \
  'PerpUpG0004.Matcher.Policy PerpUpG0004.Matcher.Layout PerpUpG0004.Matcher.Program' ''
# A proof file that no job above reads would never be checked.
check_inventory "$here/sources" "$programs/PerpUpG0004"

if (( ! dry )); then
  export -f compile fault_build written copy_beside definitions
  export here interface fixtures programs stage upstream svm work lean_path program_list matcher
  export PERPUP_STAGE="$stage" PERPUP_BASH="$BASH"
  PERPUP_LEAN_LIB="$(lean --print-libdir)"
  export PERPUP_LEAN_LIB
  unset PERPUP_CACHE PERPUP_CACHE_SALT
  if (( dev )); then
    echo 'DEVELOPMENT MODE: steps with unchanged inputs are not run again. This is not the release check.'
    export PERPUP_CACHE="$work/dev-cache"
    PERPUP_CACHE_SALT="$(lean --version; echo "$percolator_pin $svm_pin"; cat "$protocol/upstream-pins.json" "$here/build.sh" "$here/build-lib.sh" "$here/schedule.mjs")"
    export PERPUP_CACHE_SALT
  fi
  scheduled node "$here/schedule.mjs" "$plan" "$stage/logs"
fi

# The main theorems, one export for each program or for each of its parts (replay_parts.tsv). The
# matcher's proofs have a staging folder of their own.
replay() {
  local program modules theorems path
  python3 -B "$here/replay_names.py" "$here" >"$stage/replay.txt"
  while IFS=$'\t' read -r program modules theorems; do
    path="$programs_path"
    if [[ "$program" == matcher ]]; then path="$matcher_path"; fi
    LEAN_PATH="$path" "$here/../replay.sh" "$work/nanoda" "$work/replay" "$program" "$modules" "$theorems" </dev/null
  done <"$stage/replay.txt"
}
if [[ "${PERPUP_REPLAY:-0}" == 1 ]]; then run replay; fi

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
built=()
for program in percolator oracle_adapter matcher price register curve wrapper verifier wallet; do
  built+=("$program.so" "$program.log")
done
for fault in $faults; do built+=("faults/fault_$fault.so"); done
built+=(cluster.log)
if (( ! dry )); then printf '%s\n' "$cluster" >"$stage/components/cluster.log"; fi
run publish "$stage/components" "$out" "${built[@]}"
# The client that belongs to these programs: the one with the cluster's addresses.
run node "$here/sources/deliver.mjs" "$cluster" "$out/client"
if (( dev && ! dry )); then
  echo 'DEVELOPMENT MODE: done. This was not the release check; run build.sh without --dev for that.'
fi
