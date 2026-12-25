#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs the harness against the programs that ../build.sh wrote. The matcher's cases need Node. PERPUP_RECORD=1 rewrites
# the client fixture.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
components="$here/../../../.build/generations/g0004/components"
export PERPUP_CORE_ELF="${PERPUP_CORE_ELF:-$components/percolator.so}"
export PERPUP_ADAPTER_ELF="${PERPUP_ADAPTER_ELF:-$components/oracle_adapter.so}"
export PERPUP_MATCHER_ELF="${PERPUP_MATCHER_ELF:-$components/matcher.so}"
cd "$here"
cargo test --locked --offline --release "$@"
