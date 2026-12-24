#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Checks PolicyModel.lean and the axioms of every theorem; see ../../tools/check_proofs.py.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PROOF_LEDGER="$(mktemp)"
export PROOF_LEDGER
trap 'rm -f -- "$PROOF_LEDGER"' EXIT
python3 "$here/../../tools/check_proofs.py" "$here/PolicyModel.lean"
python3 "$here/../../tools/check_proofs.py" --inventory "$here"
