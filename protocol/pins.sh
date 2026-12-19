#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Source this file, then: read_commit VARIABLE released.lines.localTestBaseline.leanSvm (read_version for x.y.z)
# Reads one pin from upstream-pins.json into VARIABLE. Exits the calling script when the pin is missing,
# empty or not a full 40-hex commit. The value is assigned in a separate step because a failing command
# substitution inside another command's arguments does not trigger `set -e`.
PERPUP_PINS_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"

read_commit() {
  local variable="$1" path="$2" value
  value="$(node "$PERPUP_PINS_DIR/read-pin.mjs" "$path")" || {
    printf 'Invalid pin %s: not readable from upstream-pins.json\n' "$path" >&2
    exit 1
  }
  [[ "$value" =~ ^[0-9a-f]{40}$ ]] || {
    printf 'Invalid pin %s: expected a 40-hex commit\n' "$path" >&2
    exit 1
  }
  printf -v "$variable" '%s' "$value"
}

# read_version VARIABLE next.toolchain.lean: the same for an exact x.y.z version.
read_version() {
  local variable="$1" path="$2" value
  value="$(node "$PERPUP_PINS_DIR/read-pin.mjs" "$path")" || {
    printf 'Invalid pin %s: not readable from upstream-pins.json\n' "$path" >&2
    exit 1
  }
  [[ "$value" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || {
    printf 'Invalid pin %s: expected an x.y.z version\n' "$path" >&2
    exit 1
  }
  printf -v "$variable" '%s' "$value"
}
