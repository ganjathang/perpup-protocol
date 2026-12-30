#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Runs the harness against the programs that ../build.sh wrote, and the released FEED, Register and Curve that
# ../../g0003/build.sh wrote. The matcher's cases and the client's instructions need Node. PERPUP_RECORD=1 rewrites
# the client fixture.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
# PERPUP_COMPONENTS, an absolute path, names other programs, for example <work directory>/dev-components.
components="${PERPUP_COMPONENTS:-$here/../../../.build/generations/g0004/components}"
# The fixtures are Mainnet's accounts: programs built for another cluster are refused.
if [[ -f "$components/cluster.log" && "$(cat "$components/cluster.log")" != mainnet ]]; then
  echo "$components holds programs built for $(cat "$components/cluster.log"), not for mainnet" >&2
  exit 1
fi
export PERPUP_CORE_ELF="${PERPUP_CORE_ELF:-$components/percolator.so}"
export PERPUP_ADAPTER_ELF="${PERPUP_ADAPTER_ELF:-$components/oracle_adapter.so}"
export PERPUP_MATCHER_ELF="${PERPUP_MATCHER_ELF:-$components/matcher.so}"
export PERPUP_PRICE_ELF="${PERPUP_PRICE_ELF:-$components/price.so}"
# Test code: the wallet that is a program, compiled by ../build.sh from ../sources/testing.
export PERPUP_WALLET_ELF="${PERPUP_WALLET_ELF:-$components/wallet.so}"
released="$here/../../../.build/generations/g0003"
export HARNESS_REGISTER_ELF="${HARNESS_REGISTER_ELF:-$released/register/perpup_register.so}"
export HARNESS_CURVE_ELF="${HARNESS_CURVE_ELF:-$released/curve/perpup_curve.so}"
export HARNESS_FEED_ELF="${HARNESS_FEED_ELF:-$released/feed/perpup_feed.so}"
for program in WRAPPER:wrapper/perpup_wrapper VERIFIER:verifier/perpup_verifier CORE:components/percolator \
  ADAPTER:components/oracle_adapter MATCHER:components/oracle_amm_matcher; do
  name="HARNESS_G3_${program%%:*}_ELF"
  export "$name=${!name:-$released/${program#*:}.so}"
done
export HARNESS_PROFILE="${HARNESS_PROFILE:-baseline}"
export HARNESS_G4_REGISTER_ELF="${HARNESS_G4_REGISTER_ELF:-$components/register.so}"
export HARNESS_G4_CURVE_ELF="${HARNESS_G4_CURVE_ELF:-$components/curve.so}"
export HARNESS_WRAPPER_ELF="${HARNESS_WRAPPER_ELF:-$components/wrapper.so}"
export HARNESS_VERIFIER_ELF="${HARNESS_VERIFIER_ELF:-$components/verifier.so}"
export HARNESS_MATCHER_ELF="${HARNESS_MATCHER_ELF:-$PERPUP_MATCHER_ELF}"
export HARNESS_FAULTS="${HARNESS_FAULTS:-$components/faults}"
cd "$here"
cargo test --locked --offline --release "$@"
