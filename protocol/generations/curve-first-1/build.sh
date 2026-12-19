#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Builds the curve-first-1 programs from the `released.curveFirst1` line of protocol/upstream-pins.json.
# Today it builds the upstream roles (Core, Vault, Matcher, Oracle Adapter) byte-for-byte from the pinned
# percolator-lean commit and checks each ELF against upstream's own certified index. Vault is the upstream
# build. The PerpUp programs (Launch, fee splitter, FEED) are built as ONE candidate from ONE identity set
# resolved by sources/launch/gen-terms.mjs: --profile draft
# (default) uses labelled fixture addresses for tests; --profile release takes every program ID, the treasury
# and the splitter's Vault program from generation.json and stops on any placeholder or cross-mismatch before
# anything is fetched; FEED's release publisher is refused when it is a placeholder or the draft fixture key.
# All three are certified; the splitter's, the Launch's and FEED's Lean proofs are checked; every hash and the
# resolved identities go into the receipt, and the Launch tests run against exactly those ELFs.
#
# Usage: protocol/generations/curve-first-1/build.sh [--profile draft|release] [--verify-upstream] [--run-witness] [--test] [--launch-test]
#   --verify-upstream  replays upstream's full proof check at the pin (steps 0 and 1 of percolator-lean
#           scripts/build-and-test.sh, with --wfail) and requires every Percolator.Verify module and every LeanSVM
#           module outside proof-coverage-exclusions.json to be checked. --profile release always does this and
#           ends by validating generation.json in release mode against the receipt it wrote. A draft may skip it;
#           its receipt then says the upstream proofs were not replayed and the certified digests were read from
#           source text, not proved.
#   --test  also builds upstream's other ELF targets, runs upstream's LiteSVM release tests (cargo test --release)
#           with the pinned Rust toolchain together with the fee-splitter tests, and runs the migration sizing
#           (rehearsal/sizing/).
#   --launch-test  runs the Launch LiteSVM tests (rehearsal/launch/) against the ELFs built here.
#   --run-witness  also compiles sources/fee-splitter/FeeSplitterRunWitness.lean, the kernel evaluation of a full
#           Crank and payOut run (optional; cost unknown, stopped after 36 CPU minutes on 17 December).
# Every run checks that each .lean file of this generation that states a theorem is checked here
# (proof-coverage.mjs); the result goes into the receipt.
# Every cached upstream checkout (percolator-lean and each Lake package, lean-svm included) must be at its pinned
# commit with a clean tree before anything is built (protocol/generations/verify-checkout.sh). Cached build
# outputs are not re-verified; the ELF digests are compared with upstream's certified index instead.
# Needs: lean and lake 4.36.0 on PATH, git, node, python3, rustup with the toolchain named in
# protocol/generations/rust-toolchain.toml. Output: protocol/.build/generations/curve-first-1/ (git-ignored).
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
protocol="$(cd -- "$here/../.." && pwd)"
source "$protocol/generations/absolute-path.sh"
# CURVE_FIRST_WORK_DIR exists for the checkout-verification test; builds use the default. A relative path is made
# absolute here.
work="$(absolute_target "${CURVE_FIRST_WORK_DIR:-$protocol/.build/generations/curve-first-1}")"
run_tests=0
run_launch_tests=0
verify_upstream=0
run_witness=0
profile=draft
while [[ $# -gt 0 ]]; do
  case "$1" in
    --verify-upstream) verify_upstream=1 ;;
    --run-witness) run_witness=1 ;;
    --test) run_tests=1 ;;
    --launch-test) run_launch_tests=1 ;;
    --profile) profile="${2:-}"; shift ;;
    *) printf 'Unknown argument: %s\n' "$1" >&2; exit 2 ;;
  esac
  shift
done
[[ "$profile" == draft || "$profile" == release ]] || { printf 'Unknown profile: %s\n' "$profile" >&2; exit 2; }
# A release is never built without the upstream proof replay and complete proof coverage.
[[ "$profile" == release ]] && verify_upstream=1
if [[ "$profile" == release && "$run_launch_tests" == 1 ]]; then
  printf 'The Launch tests use the draft identities; run them with --profile draft\n' >&2; exit 2
fi

# The fee splitter has no runtime configuration: its treasury owner and Vault program ID are compiled in from
# generation.json. A missing or invalid value stops the build before anything is fetched
# (sources/fee-splitter/README.md). CURVE_FIRST_GENERATION_JSON exists for that test and for draft builds from a
# generated draft manifest; it may be relative to the working directory (it is made absolute here, before the build
# changes directory). Release builds refuse it.
manifest_source="$(absolute_path "${CURVE_FIRST_GENERATION_JSON:-$here/generation.json}")" || exit 1
identities_source="$here/sources/launch/identities.json"
# One frozen configuration per build: generation.json and identities.json are copied once, here, and every step and
# sub-build (Launch, fee splitter, FEED constants) reads only these copies (gen-terms.mjs and feed-constants.mjs
# honour CURVE_FIRST_FROZEN_*). They are moved into the candidate directory below and compared with the checkout's
# files before the receipt is written. The copies start outside the work directory, which a refused build never creates.
freeze_tmp="$(mktemp -d "${TMPDIR:-/tmp}/curve-first-1-config.XXXXXX")"
trap 'rm -rf "$freeze_tmp"' EXIT
cp "$manifest_source" "$freeze_tmp/generation.json"
cp "$identities_source" "$freeze_tmp/identities.json"
export CURVE_FIRST_FROZEN_GENERATION_JSON="$freeze_tmp/generation.json" CURVE_FIRST_FROZEN_IDENTITIES_JSON="$freeze_tmp/identities.json"
manifest="$CURVE_FIRST_FROZEN_GENERATION_JSON"
splitter_src="$here/sources/fee-splitter"
# splitter-constants.mjs still validates the split and the manifest keys; the identities compiled into the
# splitter come from the one resolved identity set, and in a release they must equal the manifest's.
node "$splitter_src/splitter-constants.mjs" "$manifest" "$splitter_src/FeeSplitter.lean" > /dev/null || exit 1
# The manifest validator: release mode for a release (no placeholder anywhere), draft mode otherwise. The build
# receipt it needs in release mode is written by this run, so it is checked at the end (--before-build).
node "$protocol/generations/validate.mjs" --mode "$profile" --before-build "$manifest" > /dev/null || {
  printf 'generation.json fails %s validation (protocol/generations/validate.mjs)\n' "$profile" >&2; exit 1; }
# A release is built only from the canonical manifest of this checkout. The override is refused after validation,
# so the refusal fixture of rehearsal/launch/run-tests.sh still fails for its own reason first.
if [[ "$profile" == release && -n "${CURVE_FIRST_GENERATION_JSON:-}" ]]; then
  printf 'A release is built only from %s; CURVE_FIRST_GENERATION_JSON is refused in the release profile\n' "$here/generation.json" >&2; exit 1
fi
manifest_sha="$(shasum -a 256 "$manifest" | cut -d' ' -f1)"
manifest_canonical=true; [[ -z "${CURVE_FIRST_GENERATION_JSON:-}" ]] || manifest_canonical=false
candidate="$work/candidate"
rm -rf "$candidate"
mkdir -p "$candidate/config"
mv "$freeze_tmp/generation.json" "$freeze_tmp/identities.json" "$candidate/config/"
rmdir "$freeze_tmp"
export CURVE_FIRST_FROZEN_GENERATION_JSON="$candidate/config/generation.json" CURVE_FIRST_FROZEN_IDENTITIES_JSON="$candidate/config/identities.json"
manifest="$CURVE_FIRST_FROZEN_GENERATION_JSON"
node "$here/sources/launch/gen-terms.mjs" --profile "$profile" "$candidate" || exit 1
config_sha="$(tr -d '\n' < "$candidate/config.sha256")"
resolved_key() { node -e 'process.stdout.write(JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"))[process.argv[2]])' "$candidate/identities.resolved.json" "$1"; }
treasury_owner="$(resolved_key treasuryOwner)"
splitter_vault_program="$(resolved_key vault)"
if [[ "$profile" == release ]]; then
  [[ "$treasury_owner" == "$(node "$splitter_src/splitter-constants.mjs" --key treasuryOwner "$manifest")" &&
     "$splitter_vault_program" == "$(node "$splitter_src/splitter-constants.mjs" --key vaultProgram "$manifest")" ]] || {
    printf 'Release identity mismatch between the resolved set and the splitter manifest keys\n' >&2; exit 1; }
fi
splitter_config="$(cat "$candidate/PerpUpCurveFirst/FeeSplitterConfig.lean")"
manifest_feed_sha="$(node -e '
  const p = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).programs?.feed?.elfSha256 ?? "";
  process.stdout.write(/^[0-9a-f]{64}$/.test(p) ? p : "");
' "$manifest")"
manifest_splitter_sha="$(node -e '
  const p = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).programs?.feeSplitter?.elfSha256 ?? "";
  process.stdout.write(/^[0-9a-f]{64}$/.test(p) ? p : "");
' "$manifest")"

source "$protocol/pins.sh"
source "$protocol/generations/verify-checkout.sh"
# A qualification build uses the candidate line in its isolated draft manifest.
line="$(node -p 'require(process.argv[1]).upstream.pinsLine' "$manifest")"
[[ "$line" == released.curveFirst1 || ( "$line" == next && "$profile" == draft ) ]] || {
  echo "Unsupported curve-first-1 pins line: $line" >&2
  exit 1
}
read_commit percolator_commit "$line".percolatorLean
read_commit lean_svm_commit "$line".leanSvm
read_version lean_version "$line".toolchain.lean
rust_toolchain="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$protocol/generations/rust-toolchain.toml")"
[[ -n "$rust_toolchain" ]] || { printf 'No channel in protocol/generations/rust-toolchain.toml\n' >&2; exit 1; }
export RUSTUP_TOOLCHAIN="$rust_toolchain"

checkout="$work/percolator-lean"
mkdir -p "$work"
# One work directory serves draft and release builds (the profile-specific parts are launch-$profile and
# feed-$profile; the ELFs and the receipt are rewritten by every run). A receipt left by an earlier build must not
# sit next to ELFs this run overwrites, so it is removed before anything is built; a run that fails or is
# interrupted leaves no receipt at all, never one that describes other ELFs.
rm -f "$work/build-receipt.json"
if [[ ! -d "$checkout/.git" ]]; then
  staged="$(mktemp -d "$work/percolator-lean.XXXXXX")"
  git -C "$staged" init -q
  git -C "$staged" fetch -q --depth 1 https://github.com/aeyakovenko/percolator-lean.git "$percolator_commit"
  git -C "$staged" checkout -q --detach FETCH_HEAD
  mv "$staged" "$checkout"
fi
# Exact source before anything is built: the pinned commit, no local change, nothing untracked.
verify_checkout "$checkout" "$percolator_commit" percolator-lean || exit 1

# percolator-lean pins lean-svm itself (lake-manifest.json); the pins file must name the same revision.
manifest_lean_svm="$(node -e '
  const m = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
  const p = m.packages.find((x) => x.url.endsWith("/lean-svm.git"));
  process.stdout.write(p ? p.rev : "");
' "$checkout/lake-manifest.json")"
if [[ "$manifest_lean_svm" != "$lean_svm_commit" ]]; then
  printf 'percolator-lean pins lean-svm %s, upstream-pins.json selected leanSvm is %s\n' "$manifest_lean_svm" "$lean_svm_commit" >&2
  exit 1
fi

# Lean: the one on PATH if it is the pinned version, else the pinned release archive (leanprover/lean4 v4.36.0, digests
# as published with the release assets), checked by SHA-256 and unpacked into the build directory.
if ! { command -v lean >/dev/null && lean --version | grep -Fq "version $lean_version,"; }; then
  case "$lean_version:$(uname -s)-$(uname -m)" in
    4.36.0:Linux-x86_64) lean_asset=lean-4.36.0-linux.tar.zst
      lean_digest=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;;
    4.36.0:Darwin-arm64) lean_asset=lean-4.36.0-darwin_aarch64.tar.zst
      lean_digest=49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd ;;
    *) printf 'Lean %s required on PATH (no pinned archive for %s)\n' "$lean_version" "$(uname -sm)" >&2; exit 1 ;;
  esac
  lean_home="$work/toolchain/lean-$lean_version"
  if [[ ! -x "$lean_home/bin/lean" ]]; then
    lean_archive="$(mktemp "$work/lean-archive.XXXXXX")"
    curl --retry 3 -fsSL "https://github.com/leanprover/lean4/releases/download/v$lean_version/$lean_asset" -o "$lean_archive"
    if [[ "$(shasum -a 256 "$lean_archive" | cut -d' ' -f1)" != "$lean_digest" ]]; then
      rm -f "$lean_archive"; printf 'Lean archive %s does not match its pinned SHA-256\n' "$lean_asset" >&2; exit 1
    fi
    lean_staged="$(mktemp -d "$work/toolchain.XXXXXX")"
    tar --zstd -xf "$lean_archive" --strip-components=1 -C "$lean_staged"
    rm -f "$lean_archive"
    mkdir -p "$work/toolchain"
    mv "$lean_staged" "$lean_home"
  fi
  export PATH="$lean_home/bin:$PATH"
fi
if ! lean --version | grep -Fq "version $lean_version,"; then
  printf 'Lean %s required on PATH; found: %s\n' "$lean_version" "$(lean --version 2>&1 || true)" >&2
  exit 1
fi
printf 'pins           percolator-lean %s, lean-svm %s; %s\n' "$percolator_commit" "$lean_svm_commit" "$(lean --version)"

# Let Lake materialize the dependencies at the manifest revisions without building, then verify every one
# (lean-svm included) is the exact pinned commit with a clean tree.
(cd "$checkout" && lake env true)
verify_checkout "$checkout/.lake/packages/lean-svm" "$lean_svm_commit" lean-svm || exit 1
verify_lake_packages "$checkout" || exit 1

# role:certified index name:module:entrypoint:ELF file (upstream names, so upstream's certified index applies unchanged)
targets=(
  core:core:Percolator.Core.Dispatch:Percolator.Core.entrypoint:percolator.so
  vault:percolatorVault:Percolator.PercolatorVault:Percolator.PercolatorVault.entrypoint:percolator_vault.so
  matcher:oracleAmmMatcher:Percolator.OracleAmmMatcher:Percolator.OracleAmmMatcher.entrypoint:oracle_amm_matcher.so
  oracleAdapter:oracleAdapter:Percolator.OracleAdapter:Percolator.OracleAdapter.entrypoint:oracle_adapter.so
)

cd "$checkout"
modules=()
for target in "${targets[@]}"; do IFS=: read -r _ _ module _ _ <<<"$target"; modules+=("$module"); done
lake build "${modules[@]}"
lake build lean-svm:lean-svm
compiler="$checkout/.lake/packages/lean-svm/.lake/build/bin/lean-svm"
compiler_lib="$checkout/.lake/packages/lean-svm/.lake/build/lib/lean"

# Upstream's full proof check at the pin: steps 0 and 1 of scripts/build-and-test.sh (the orphan and certified
# index checks, then `lake build Percolator ... TypedHygieneCheck`), with warnings as errors. The umbrella module
# `Percolator` imports every Percolator module, the proofs included (upstream issue 170).
upstream_proof_targets=(
  Percolator Percolator.Core.Dispatch Percolator.Matcher Percolator.OracleAdapter
  Percolator.RewardModule Percolator.InsuranceModule Percolator.PercolatorVault
  Percolator.EvilMatcher Percolator.LimitMatcher Percolator.OracleAmmMatcher
  Percolator.EwmaOracle Percolator.GovernanceModule Percolator.IncentivesModule
  Examples.Noop Percolator.Verify.TypedCompanionFixes Percolator.Verify.TypedHygieneCheck
)
coverage_roots=("${modules[@]}")
upstream_status=skipped
upstream_seconds=null
upstream_orphans=null
if [[ "$verify_upstream" == 1 ]]; then
  # Upstream's checks use Python 3.10 syntax; 3.9 fails with a TypeError on `str | None`.
  python3 -c 'import sys; sys.exit(sys.version_info < (3, 10))' || {
    printf 'Python 3.10 or newer required for upstream checks; found %s\n' "$(python3 --version 2>&1)" >&2
    exit 1
  }
  started=$SECONDS
  python3 -I -B scripts/check_orphans.py | tee "$work/upstream-orphans.txt"
  python3 -I -B scripts/check_certified_artifacts.py
  lake build --wfail "${upstream_proof_targets[@]}"
  # lean-svm's own `lake build` (its sanctioned proof check) leaves its regression and hygiene leaves out; several
  # are kernel-checked regressions of the certification rules Core, Vault and the Matchers rely on. Build them too.
  leaves_text="$(node "$here/proof-coverage.mjs" --checkout "$checkout" --generation "$here" --lean-svm-main \
    --roots "$(IFS=,; printf '%s' "${upstream_proof_targets[*]}")" --leaves)"
  leaves=()
  while IFS= read -r leaf; do [[ -z "$leaf" ]] || leaves+=("$leaf"); done <<<"$leaves_text"
  [[ ${#leaves[@]} == 0 ]] || lake build --wfail "${leaves[@]}"
  upstream_seconds=$((SECONDS - started))
  upstream_orphans="\"$(tail -1 "$work/upstream-orphans.txt")\""
  upstream_status=replayed
  coverage_roots+=("${upstream_proof_targets[@]}" ${leaves[@]+"${leaves[@]}"})
fi
# The expected ELF digests below are read from TypedCertifiedIndex.lean as text. They are proved upstream values
# only when that module was elaborated and checked in this run.
if [[ "$upstream_status" == replayed ]]; then
  digest_status="checked in this run (TypedCertifiedIndex elaborated by the upstream proof replay)"
  digests_proved=true
else
  digest_status="read from TypedCertifiedIndex.lean source text, not proved: upstream proofs not replayed in this run (draft)"
  digests_proved=false
fi

elf_dir="$work/elf"
mkdir -p "$elf_dir"
index="$checkout/Percolator/Verify/TypedCertifiedIndex.lean"
expected_digest() {
  sed -n '/^def CertifiedTarget.expectedDigest/,/^$/p' "$index" | sed -n "s/^  | \\.$1 => \"\\([0-9a-f]*\\)\"\$/\\1/p"
}

receipt_rows=()
mismatch=0
for target in "${targets[@]}"; do
  IFS=: read -r role certified module entry file <<<"$target"
  LEAN_PATH="$checkout/.lake/build/lib/lean:$compiler_lib" \
    "$compiler" build "$module" "$entry" -o "$elf_dir/$file" --certify > "$elf_dir/${file%.so}.certify.log" 2>&1 || {
      printf 'Compile failed for %s; log: %s\n' "$role" "$elf_dir/${file%.so}.certify.log" >&2
      exit 1
    }
  actual="$(shasum -a 256 "$elf_dir/$file" | cut -d' ' -f1)"
  size="$(wc -c < "$elf_dir/$file" | tr -d ' ')"
  expected="$(expected_digest "$certified")"
  matches=false
  if [[ "$actual" == "$expected" ]]; then matches=true; else mismatch=1; fi
  printf '%-14s %s %8s bytes upstream-certified=%s digest-proved=%s\n' "$role" "$actual" "$size" "$matches" "$digests_proved"
  receipt_rows+=("\"$role\":{\"elf\":\"$file\",\"sha256\":\"$actual\",\"size\":$size,\"upstreamCertifiedSha256\":\"$expected\",\"matchesUpstreamCertified\":$matches,\"upstreamCertifiedProved\":$digests_proved}")
done

# Fee splitter (PerpUp code; trading fees split 80 % to LP capital and 20 % to the treasury): compiled with the constants module generated above, its proofs
# checked by Lean, its ELF hash recorded and compared with generation.json once that holds a real hash.
# Proof modules in import order (proofs/README.md). Any error, `sorry`, warning or axiom outside Lean's three
# standard axioms fails the build; FeeSplitterAudit additionally rejects `∃ x, P x → Q x` statements, unused
# hypotheses and specifications without their witness or negative control in FeeSplitterSanity.
# FeeSplitterRunWitness (kernel runs of the real crank and payOut) is compiled only with --run-witness; its
# cost is unknown (stopped after 36 CPU minutes on 17 December) and it is excluded from proof coverage by name
# (proof-coverage-exclusions.json, proofs/README.md).
splitter_proof_modules=(FeeSplitterProofs FeeSplitterSource FeeSplitterSanity FeeSplitterAudit)
[[ "$run_witness" == 1 ]] && splitter_proof_modules+=(FeeSplitterRunWitness)
# Every generation source a step compiles with Lean is recorded here right after the compile succeeds; the
# coverage check below takes the checked list from this record, not from a hand-written list.
compiled_record="$work/compiled-sources.txt"
: > "$compiled_record"
splitter_stage="$work/fee-splitter"
rm -rf "$splitter_stage"
mkdir -p "$splitter_stage/PerpUpCurveFirst"
printf '%s\n' "$splitter_config" > "$splitter_stage/PerpUpCurveFirst/FeeSplitterConfig.lean"
cp "$splitter_src/FeeSplitter.lean" "$splitter_stage/PerpUpCurveFirst/"
for module in "${splitter_proof_modules[@]}"; do cp "$splitter_src/$module.lean" "$splitter_stage/PerpUpCurveFirst/"; done
# The witnesses build lean-svm's serialized-input model (LeanSVM.Verify.World).
lake build LeanSVM.Verify.World
splitter_lean_path="$checkout/.lake/build/lib/lean:$compiler_lib:$splitter_stage"
for module in FeeSplitterConfig FeeSplitter "${splitter_proof_modules[@]}"; do
  module_start="$(date +%s)"
  (cd "$splitter_stage" && LEAN_PATH="$splitter_lean_path" lean --root=. \
    -o "PerpUpCurveFirst/$module.olean" "PerpUpCurveFirst/$module.lean") > "$splitter_stage/$module.log" 2>&1 || {
      printf 'Lean check failed for PerpUpCurveFirst.%s:\n' "$module" >&2
      grep -v 'depends on axioms' "$splitter_stage/$module.log" | head -30 >&2
      exit 1
    }
  printf 'feeSplitter    checked %-18s %5ss\n' "$module" "$(( $(date +%s) - module_start ))"
  [[ "$module" == FeeSplitterConfig ]] || printf 'sources/fee-splitter/%s.lean\n' "$module" >> "$compiled_record"
done
splitter_proof_failure=0
for module in "${splitter_proof_modules[@]}"; do
  log="$splitter_stage/$module.log"
  bad_axioms="$(grep -o 'depends on axioms: \[[^]]*\]' "$log" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' \
    | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  if [[ -n "$bad_axioms" ]] || grep -q "declaration uses 'sorry'" "$log" || grep -qE '^[^ ]+:[0-9]+:[0-9]+: warning' "$log"; then
    printf 'Fee splitter proof module %s failed the audit (axioms, sorry or warnings); log: %s\n' "$module" "$log" >&2
    grep -E "warning|sorry" "$log" | head -10 >&2
    splitter_proof_failure=1
  fi
done
audit_log="$splitter_stage/FeeSplitterAudit.log"
[[ "$run_witness" == 1 ]] && audit_log="$splitter_stage/FeeSplitterRunWitness.log"
grep -q '^fee-splitter audit (' "$audit_log" || {
  printf 'The fee-splitter audit printed no result; log: %s\n' "$audit_log" >&2; splitter_proof_failure=1; }
[[ "$splitter_proof_failure" == 0 ]] || exit 1
printf 'feeSplitter    %s\n' "$(grep -o 'fee-splitter audit (.*' "$audit_log")"
LEAN_PATH="$splitter_lean_path" "$compiler" build PerpUpCurveFirst.FeeSplitter PerpUpCurveFirst.FeeSplitter.entrypoint \
  -o "$elf_dir/perpup_fee_splitter.so" --certify > "$elf_dir/perpup_fee_splitter.certify.log" 2>&1 || {
    printf 'Compile failed for feeSplitter; log: %s\n' "$elf_dir/perpup_fee_splitter.certify.log" >&2
    exit 1
  }
splitter_sha="$(shasum -a 256 "$elf_dir/perpup_fee_splitter.so" | cut -d' ' -f1)"
splitter_size="$(wc -c < "$elf_dir/perpup_fee_splitter.so" | tr -d ' ')"
if [[ -n "$manifest_splitter_sha" ]]; then
  splitter_matches=false
  if [[ "$splitter_sha" == "$manifest_splitter_sha" ]]; then splitter_matches=true; else mismatch=1; fi
  splitter_manifest="\"$manifest_splitter_sha\""
else
  splitter_matches=null
  splitter_manifest=null
fi
printf '%-14s %s %8s bytes treasuryOwner=%s vaultProgram=%s matches-manifest=%s\n' feeSplitter "$splitter_sha" "$splitter_size" \
  "$treasury_owner" "$splitter_vault_program" "$splitter_matches"
receipt_rows+=("\"feeSplitter\":{\"elf\":\"perpup_fee_splitter.so\",\"sha256\":\"$splitter_sha\",\"size\":$splitter_size,\"treasuryOwner\":\"$treasury_owner\",\"vaultProgram\":\"$splitter_vault_program\",\"manifestSha256\":$splitter_manifest,\"matchesManifest\":$splitter_matches}")

# Launch: the same identity profile as the splitter, certified by build-launch.sh.
"$here/sources/launch/build-launch.sh" "$profile" "$elf_dir/perpup_launch.so" > /dev/null
printf 'sources/launch/Launch.lean\n' >> "$compiled_record"
[[ "$(tr -d '\n' < "$work/launch-$profile/config.sha256")" == "$config_sha" ]] || {
  printf 'The Launch was built from a different configuration (configSha256) than the splitter\n' >&2; exit 1; }
launch_sha="$(shasum -a 256 "$elf_dir/perpup_launch.so" | cut -d' ' -f1)"
launch_size="$(wc -c < "$elf_dir/perpup_launch.so" | tr -d ' ')"
printf '%-14s %s %8s bytes %s identities, certified\n' launch "$launch_sha" "$launch_size" "$profile"
# Launch proofs (sources/launch/proofs/README.md): checked against the Launch module just compiled (orphan check,
# heuristic lint, Lean audit of the elaborated environment, audit self-test); any failure stops the build. check.sh
# records each proof file it compiled.
"$here/sources/launch/proofs/check.sh" "$work/launch-$profile" "$compiler_lib" "$compiled_record"
receipt_rows+=("\"launch\":{\"elf\":\"perpup_launch.so\",\"sha256\":\"$launch_sha\",\"size\":$launch_size,\"certified\":true}")
# FEED: the same identity profile (program ID role `feed`, publisher `feedPublisher`), certified, proofs checked.
"$here/sources/feed/build-feed.sh" "$profile" "$elf_dir/perpup_feed.so" > /dev/null
printf 'sources/feed/Feed.lean\nsources/feed/FeedProofs.lean\n' >> "$compiled_record"
[[ "$(tr -d '\n' < "$work/feed-$profile/config.sha256")" == "$config_sha" ]] || {
  printf 'FEED was built from a different configuration (configSha256) than the Launch and the splitter\n' >&2; exit 1; }
feed_sha="$(shasum -a 256 "$elf_dir/perpup_feed.so" | cut -d' ' -f1)"
feed_size="$(wc -c < "$elf_dir/perpup_feed.so" | tr -d ' ')"
if [[ -n "$manifest_feed_sha" ]]; then
  feed_matches=false
  if [[ "$feed_sha" == "$manifest_feed_sha" ]]; then feed_matches=true; else mismatch=1; fi
  feed_manifest="\"$manifest_feed_sha\""
else
  feed_matches=null
  feed_manifest=null
fi
printf '%-14s %s %8s bytes %s identities, certified, matches-manifest=%s\n' feed "$feed_sha" "$feed_size" "$profile" "$feed_matches"
receipt_rows+=("\"feed\":{\"elf\":\"perpup_feed.so\",\"sha256\":\"$feed_sha\",\"size\":$feed_size,\"certified\":true,\"manifestSha256\":$feed_manifest,\"matchesManifest\":$feed_matches}")

# Coverage of this run. proof-coverage.mjs discovers the generation's proof files itself (any file stating a
# theorem, any *Proofs.lean, anything in a proofs/ directory at any depth) and fails on one the compile record does
# not contain. Upstream proofs are required when replayed. A step that compiles a new source (FEED's proofs, for
# example) appends it to the record after its compile.
# The heuristic lint of the Launch proofs also runs on every other recorded generation proof file (the splitter's
# and FEED's): no sorry, admit, native_decide, axiom, opaque, unsafe, implemented_by, extern, weakening option
# or `∃ … → …` statement.
other_proof_files=()
while IFS= read -r f; do
  [[ -z "$f" || "$f" == sources/launch/proofs/* ]] || ! grep -qE '^\s*(theorem|lemma)\s' "$here/$f" || other_proof_files+=("$here/$f")
done < "$compiled_record"
[[ ${#other_proof_files[@]} -eq 0 ]] || node "$here/proof-source-audit.mjs" "${other_proof_files[@]}" || {
  printf 'Proof source lint failed (lines above)\n' >&2; exit 1; }
coverage_flags=()
[[ "$verify_upstream" == 1 ]] && coverage_flags+=(--require-upstream)
coverage_status=0
node "$here/proof-coverage.mjs" --checkout "$checkout" --generation "$here" --lean-svm-main \
  --roots "$(IFS=,; printf '%s' "${coverage_roots[*]}")" --compiled "$compiled_record" \
  ${coverage_flags[@]+"${coverage_flags[@]}"} > "$work/proof-coverage.json" || coverage_status=$?
[[ "$coverage_status" == 0 ]] || { printf 'Proof coverage failed; report: %s\n' "$work/proof-coverage.json" >&2; exit 1; }

# The frozen configuration must still be the checkout's: a change during the build means the ELFs above and the
# files a later step reads (write-identities, deploy, release-manifest) could disagree.
cmp -s "$CURVE_FIRST_FROZEN_GENERATION_JSON" "$manifest_source" && cmp -s "$CURVE_FIRST_FROZEN_IDENTITIES_JSON" "$identities_source" || {
  printf 'generation.json or identities.json changed during the build; nothing recorded, rebuild\n' >&2; exit 1; }
joined="$(IFS=,; printf '%s' "${receipt_rows[*]}")"
upstream_command="lake build --wfail ${upstream_proof_targets[*]}"
[[ "$upstream_status" == replayed && ${#leaves[@]} -gt 0 ]] && upstream_command+="; lake build --wfail ${leaves[*]}"
cat > "$work/build-receipt.json" <<JSON
{"generation":"curve-first-1","identityProfile":"$profile","manifest":{"sha256":"$manifest_sha","canonical":$manifest_canonical},"configSha256":"$config_sha","identities":$(cat "$candidate/identities.resolved.json"),"percolatorLean":"$percolator_commit","leanSvm":"$lean_svm_commit","lean":"$lean_version","rust":"$rust_toolchain","upstreamProofs":{"status":"$upstream_status","command":"$upstream_command","seconds":$upstream_seconds,"orphanCheck":$upstream_orphans,"certifiedDigests":"$digest_status"},"proofCoverage":$(cat "$work/proof-coverage.json"),"programs":{$joined},"notBuilt":[]}
JSON
node -e 'JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"))' "$work/build-receipt.json"
printf 'Upstream proofs: %s; coverage: %s\n' "$upstream_status" \
  "$(node -e 'const c = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")); console.log(`Percolator.Verify ${c.percolatorVerify.checked}/${c.percolatorVerify.modules}, LeanSVM ${c.leanSvm.checked}/${c.leanSvm.modules} (${c.leanSvm.excluded.length} excluded), generation proof files ${c.generationProofFiles.checked}/${c.generationProofFiles.files.length} (excluded, not checked: [${(c.generationProofFiles.excluded ?? []).map((e) => e.file)}]), complete=${c.complete}`)' "$work/proof-coverage.json")"
printf 'Receipt: %s\n' "$work/build-receipt.json"
if [[ "$profile" == release ]]; then
  node "$protocol/generations/validate.mjs" --mode release --receipt "$work/build-receipt.json" "$manifest" || {
    printf 'The release receipt fails release validation\n' >&2; exit 1; }
fi

# The test steps below build their own variants from the checkout's files, as standalone runs do.
unset CURVE_FIRST_FROZEN_GENERATION_JSON CURVE_FIRST_FROZEN_IDENTITIES_JSON
if [[ "$run_tests" == 1 ]]; then
  # Upstream's tests load every companion ELF from build/, so build the rest of upstream's set there too.
  extra=(
    Percolator.Matcher:Percolator.Matcher.entrypoint:matcher.so
    Percolator.RewardModule:Percolator.RewardModule.entrypoint:reward_module.so
    Percolator.InsuranceModule:Percolator.InsuranceModule.entrypoint:insurance_module.so
    Percolator.EvilMatcher:Percolator.EvilMatcher.entrypoint:evil_matcher.so
    Percolator.LimitMatcher:Percolator.LimitMatcher.entrypoint:limit_matcher.so
    Percolator.EwmaOracle:Percolator.EwmaOracle.entrypoint:ewma_oracle.so
    Percolator.GovernanceModule:Percolator.GovernanceModule.entrypoint:governance_module.so
    Percolator.IncentivesModule:Percolator.IncentivesModule.entrypoint:incentives_module.so
    Examples.Noop:Examples.Noop.entrypoint:noop.so
  )
  extra_modules=()
  for target in "${extra[@]}"; do IFS=: read -r module _ _ <<<"$target"; extra_modules+=("$module"); done
  lake build "${extra_modules[@]}"
  mkdir -p "$checkout/build"
  cp "$elf_dir"/*.so "$checkout/build/"
  for target in "${extra[@]}"; do
    IFS=: read -r module entry file <<<"$target"
    LEAN_PATH="$checkout/.lake/build/lib/lean:$compiler_lib" \
      "$compiler" build "$module" "$entry" -o "$checkout/build/$file" --certify > "$checkout/build/${file%.so}.certify.log" 2>&1 || {
        printf 'Compile failed for %s; log: %s\n' "$module" "$checkout/build/${file%.so}.certify.log" >&2
        exit 1
      }
  done
  # The single-transaction migration sizing runs inside upstream's harness (rehearsal/sizing/README.md). Its
  # source additions are removed again on exit and boring_tests.rs is restored from a copy taken before the
  # change, so the cached checkout passes verify_checkout next time.
  "$here/rehearsal/sizing/build-standin.sh" "$checkout/build/perpup_migration_standin.so"
  # The fee-splitter tests (sources/fee-splitter/fee_splitter_tests.rs) join the same harness the same way.
  harness_backup="$(mktemp "$work/boring_tests.rs.XXXXXX")"
  cp "$checkout/svm-runner/src/boring_tests.rs" "$harness_backup"
  restore_harness() {
    rm -f "$checkout/svm-runner/src/perpup_migration_sizing.rs" "$checkout/svm-runner/src/perpup_fee_splitter_tests.rs"
    cp "$harness_backup" "$checkout/svm-runner/src/boring_tests.rs" && rm -f "$harness_backup"
  }
  trap restore_harness EXIT
  cp "$here/rehearsal/sizing/migration_sizing.rs" "$checkout/svm-runner/src/perpup_migration_sizing.rs"
  cp "$splitter_src/fee_splitter_tests.rs" "$checkout/svm-runner/src/perpup_fee_splitter_tests.rs"
  printf '\n#[cfg(test)]\n#[path = "perpup_migration_sizing.rs"]\nmod perpup_migration_sizing;\n' >> "$checkout/svm-runner/src/boring_tests.rs"
  printf '\n#[cfg(test)]\n#[path = "perpup_fee_splitter_tests.rs"]\nmod perpup_fee_splitter_tests;\n' >> "$checkout/svm-runner/src/boring_tests.rs"
  export PERPUP_FEE_SPLITTER_TREASURY_OWNER="$treasury_owner" PERPUP_FEE_SPLITTER_VAULT_PROGRAM="$splitter_vault_program"
  rustc --version
  cargo test --manifest-path "$checkout/svm-runner/Cargo.toml" --release --locked
  cargo test --manifest-path "$checkout/svm-runner/Cargo.toml" --release --locked perpup_single_tx_migration_sizing -- --nocapture \
    | grep '^PERPUP_SIZING ' | sed 's/^PERPUP_SIZING //' > "$work/migration-sizing.jsonl"
  printf 'Sizing: %s\n' "$work/migration-sizing.jsonl"
  cargo test --manifest-path "$checkout/svm-runner/Cargo.toml" --release --locked perpup_fee_splitter -- --nocapture --test-threads 1 \
    | node "$splitter_src/observations.mjs" > "$work/fee-splitter-crank.jsonl"
  printf 'Fee splitter observations: %s\n' "$work/fee-splitter-crank.jsonl"
fi
if [[ "$run_launch_tests" == 1 ]]; then
  "$here/rehearsal/launch/run-tests.sh"
fi
exit "$mismatch"
