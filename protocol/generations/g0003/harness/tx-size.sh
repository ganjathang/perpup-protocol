#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Usage: tx-size.sh <account-list.json>...   Fails when a signed transaction exceeds 1,232 bytes.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
export CARGO_TARGET_DIR="$here/target"
paths=()
for path in "$@"; do paths+=("$(cd -- "$(dirname -- "$path")" && pwd)/$(basename -- "$path")"); done
cd "$here"
exec cargo run --quiet --locked --offline --release --jobs "${HARNESS_JOBS:-4}" --bin tx-size -- ${paths[@]+"${paths[@]}"}
