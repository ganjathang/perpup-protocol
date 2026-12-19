#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Scenario driver for `conformance-runner record`: runs one test of the instrumented LiteSVM harness in its own
# process. The recorder is configured through the CONFORMANCE_* environment variables the runner sets.
# Usage: driver.sh <test-binary> <test function name>
set -euo pipefail
bin="$1"; scenario="$2"
full="$("$bin" --list 2>/dev/null | sed -n 's/: test$//p' | grep -E "(^|::)${scenario}\$" | head -n 2)"
[[ "$(printf '%s\n' "$full" | grep -c .)" == 1 ]] || { printf 'scenario %s matches %s tests\n' "$scenario" "$(printf '%s\n' "$full" | grep -c .)" >&2; exit 1; }
exec "$bin" --exact "$full" --nocapture --test-threads=1 > /dev/null
