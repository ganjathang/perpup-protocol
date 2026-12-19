#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: bash GraduateIntegrationTest.sh PINNED_PERCOLATOR_LEAN_CHECKOUT
# Set PERPUP_GRADUATE_{LAUNCH,FEED,CORE,ADAPTER,MATCHER}_ELF to local binaries.
set -euo pipefail

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
checkout="$(cd -- "${1:?pinned Percolator Lean checkout required}" && pwd)"
pin="$(node -p 'require(process.argv[1]).upstream.percolatorLean' "$here/../../spec/terms.json")"
[[ "$(git -C "$checkout" rev-parse HEAD)" == "$pin" ]]
[[ -z "$(git -C "$checkout" status --porcelain --untracked-files=all -- svm-runner)" ]]

for kind in LAUNCH FEED CORE ADAPTER MATCHER; do
  name="PERPUP_GRADUATE_${kind}_ELF"
  file="${!name:?local ELF path required}"
  absolute="$(cd -- "$(dirname -- "$file")" && pwd)/$(basename -- "$file")"
  digest="${kind}_SHA256"
  case "$kind" in
    LAUNCH|FEED) expected="${!digest:?expected digest required}" ;;
    *) expected="$(node "$here/../../../../../tools/spec/g1-pins.mjs" "$kind")"
       [[ "${!digest:-$expected}" == "$expected" ]] || { echo "$kind conflicts with G1 qualification" >&2; exit 1; } ;;
  esac
  [[ "$(shasum -a 256 "$absolute" | cut -d' ' -f1)" == "$expected" ]] || {
    echo "$kind digest mismatch" >&2
    exit 1
  }
  shasum -a 256 "$absolute"
  export "$name=$absolute"
done

runner="$(mktemp -d)"
trap 'rm -rf -- "$runner"' EXIT
git -C "$checkout" archive "$pin:svm-runner" src | tar -xf - -C "$runner"
sed 's/^litesvm = "0.18.2"$/litesvm = { version = "0.18.2", features = ["precompiles"] }/' \
  "$checkout/svm-runner/Cargo.toml" > "$runner/Cargo.toml"
grep -q 'features = \["precompiles"\]' "$runner/Cargo.toml"
cat >> "$runner/Cargo.toml" <<'TOML'
solana-address-lookup-table-interface = { version = "=3.2.0", features = ["wincode"] }
wincode = "=0.6.3"
TOML
cp "$here/../../../curve-first-1/sources/feed/runner/Cargo.lock" "$runner/Cargo.lock"
# Only expose already pinned packages in the temporary runner. Keep every resolved package version.
python3 - "$runner/Cargo.lock" <<'PY'
from pathlib import Path
import sys

lock = Path(sys.argv[1])
packages = lock.read_text().split("[[package]]")
assert sum('name = "wincode"' in pkg.splitlines() for pkg in packages) == 1
dependencies = {
    'name = "svm-runner"': ['solana-address-lookup-table-interface', 'wincode'],
    'name = "solana-address-lookup-table-interface"': ['wincode'],
}
for name, extra in dependencies.items():
    indices = [index for index, package in enumerate(packages) if name in package.splitlines()]
    assert len(indices) == 1, name
    index = indices[0]
    start, body = packages[index].split("dependencies = [", 1)
    deps, rest = body.split("\n]", 1)
    lines = set(deps.splitlines()[1:])
    lines.update(f' "{dep}",' for dep in extra)
    packages[index] = start + "dependencies = [\n" + "\n".join(sorted(lines)) + "\n]" + rest
lock.write_text("[[package]]".join(packages))
PY
cp "$here/GraduateTest.rs" "$runner/src/graduate_test.rs"
cp "$here/GraduateAggregateTest.rs" "$runner/src/"
printf '\n#[path = "GraduateAggregateTest.rs"]\nmod aggregate_test;\n' >> "$runner/src/graduate_test.rs"
printf '\n#[cfg(test)]\nmod graduate_test;\n' >> "$runner/src/main.rs"
export RUSTUP_TOOLCHAIN="$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$here/../../../rust-toolchain.toml")"
cargo test --manifest-path "$runner/Cargo.toml" --locked --offline --release g0001_graduate_ -- --nocapture
