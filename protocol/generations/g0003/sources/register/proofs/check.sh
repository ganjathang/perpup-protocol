#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Checks RegisterModel.lean and the axioms of every theorem; see ../../tools/check_proofs.py.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
exec python3 "$here/../../tools/check_proofs.py" "$here/RegisterModel.lean"
