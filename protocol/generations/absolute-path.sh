#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Source this file.
#   absolute_path FILE   prints the absolute path of an existing file (symbolic links in the directory part
#                        resolved), whatever the caller's working directory; returns 1 and says why when FILE is
#                        missing or is not a regular file. build.sh uses it so that a relative
#                        CURVE_FIRST_GENERATION_JSON keeps working after the build changes directory.
#   absolute_target PATH prints PATH made absolute against the working directory, without requiring it to exist
#                        (a work directory the build has not created yet).

absolute_path() {
  local file="$1" dir
  if [[ ! -f "$file" ]]; then
    printf 'absolute_path: %s is not a regular file\n' "$file" >&2
    return 1
  fi
  dir="$(CDPATH= cd -- "$(dirname -- "$file")" && pwd -P)" || return 1
  printf '%s/%s\n' "$dir" "$(basename -- "$file")"
}

absolute_target() {
  local path="$1"
  [[ "$path" == /* ]] || path="$PWD/$path"
  printf '%s\n' "${path%/}"
}
