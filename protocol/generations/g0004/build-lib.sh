# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Source this file: the steps of build.sh that schedule.test.mjs runs without Lean. build.sh defines `run`, and the
# lists `staged`, `compiled` and `checked`.

# Copy proofs into one folder of staging: <folder> <file...>. A name that is there already would hide a file.
stage_proofs() {
  local folder="$1" file
  shift
  for file in "$@"; do
    if [[ -e "$folder/${file##*/}" ]]; then
      echo "$file would overwrite $folder/${file##*/}" >&2
      return 1
    fi
    run cp "$file" "$folder/"
    staged+="$file"$'\n'
  done
}

# Every Lean file in a folder named proofs is planned: <sources> <folder of the staged proofs>. The matcher's are
# compiled where they are; the others are staged and their copy is checked.
check_inventory() {
  local file files planned count=0
  files="$(find "$1" -path '*/proofs/*.lean')" || return 1
  while IFS= read -r file; do
    case "$file" in
      */matcher/proofs/*) [[ $'\n'"$compiled" == *$'\n'"$file"$'\n'* ]] && planned=1 || planned=0 ;;
      *) [[ $'\n'"$staged" == *$'\n'"$file"$'\n'* && $'\n'"$checked" == *$'\n'"$2/${file##*/}"$'\n'* ]] && planned=1 || planned=0 ;;
    esac
    if (( ! planned )); then
      echo "build.sh does not check $file" >&2
      return 1
    fi
    count=$((count + 1))
  done < <(printf '%s' "${files:+$files$'\n'}" | LC_ALL=C sort)
  if (( ! count )); then
    echo "no proofs found in $1" >&2
    return 1
  fi
}

# The names of the faulty Wrappers: <faults.mjs>.
fault_list() {
  local list
  if ! list="$(node "$1")" || [[ -z "$list" ]]; then
    echo "cannot list the faults of $1" >&2
    return 1
  fi
  printf '%s\n' "$list"
}

# Replace <destination> by exactly the given files of <folder>: <folder> <destination> <file...>. Refused unless the
# programs and logs in the folder are these files, each with content.
publish() {
  local from="$1" to="$2" found wanted fresh file
  shift 2
  found="$(cd "$from" && find . -type f \( -name '*.so' -o -name '*.log' \) | sed 's|^\./||' | LC_ALL=C sort)" || return 1
  wanted="$(printf '%s\n' "$@" | LC_ALL=C sort)"
  if [[ "$found" != "$wanted" ]]; then
    printf 'the files in %s are not the expected ones. Expected:\n%s\nfound:\n%s\n' "$from" "$wanted" "$found" >&2
    return 1
  fi
  for file in "$@"; do
    [[ -s "$from/$file" ]] || { echo "$from/$file is empty" >&2; return 1; }
  done
  mkdir -p "$(dirname "$to")" || return 1
  fresh="$(mktemp -d "$to.new.XXXXXX")" || return 1
  chmod 755 "$fresh"
  for file in "$@"; do
    mkdir -p "$(dirname "$fresh/$file")" && cp "$from/$file" "$fresh/$file" || { rm -rf -- "$fresh"; return 1; }
  done
  rm -rf -- "$to" && mv "$fresh" "$to"
}

# Run a command that stops what it started when told to: <command...>. Bash hands INT, TERM and HUP on to it and waits.
scheduled() {
  local child code=0 stopped=0 again
  "$@" &
  child=$!
  trap 'stopped=130; kill -TERM "$child" 2>/dev/null || :' INT
  trap 'stopped=143; kill -TERM "$child" 2>/dev/null || :' TERM
  trap 'stopped=129; kill -TERM "$child" 2>/dev/null || :' HUP
  wait "$child" || code=$?
  while kill -0 "$child" 2>/dev/null; do
    again=0
    wait "$child" || again=$?
    (( again != 127 )) || break # no child of this shell any more
  done
  trap - INT TERM HUP
  if (( stopped )); then exit "$stopped"; fi
  return "$code"
}
