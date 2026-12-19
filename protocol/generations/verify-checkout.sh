#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: 2026 The PerpUp Authors
# Source this file. Exact-source checks for cached upstream checkouts, run before anything is built from them.
#   verify_checkout DIR COMMIT LABEL   HEAD of DIR is exactly COMMIT and the tree has no staged, modified or
#                                      untracked files (files the repository itself ignores are allowed).
#   verify_lake_packages CHECKOUT      every package in CHECKOUT/lake-manifest.json is checked out under
#                                      CHECKOUT/.lake/packages at its pinned revision and is clean.
# Both print the reason and return 1 on the first failure.

verify_checkout() {
  local dir="$1" commit="$2" label="$3" head status
  if ! head="$(git -C "$dir" rev-parse --verify HEAD 2>/dev/null)"; then
    printf '%s: %s is not a git checkout\n' "$label" "$dir" >&2
    return 1
  fi
  if [[ "$head" != "$commit" ]]; then
    printf '%s: %s is at %s, the pin is %s. Remove the cached checkout before retrying.\n' "$label" "$dir" "$head" "$commit" >&2
    return 1
  fi
  if ! status="$(git -C "$dir" status --porcelain --untracked-files=all)"; then
    printf '%s: cannot read the status of %s\n' "$label" "$dir" >&2
    return 1
  fi
  if [[ -n "$status" ]]; then
    printf '%s: %s differs from %s. Remove the cached checkout before retrying:\n%s\n' "$label" "$dir" "$commit" "$status" >&2
    return 1
  fi
}

verify_lake_packages() {
  local checkout="$1" name rev listing
  if ! listing="$(node -e '
    const m = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
    for (const p of m.packages) {
      if (p.type !== "git" || !/^[0-9a-f]{40}$/.test(p.rev)) { console.error(`unpinned package ${p.name}`); process.exit(1); }
      console.log(`${p.name.replace(/^«|»$/g, "")}\t${p.rev}`);
    }
  ' "$checkout/lake-manifest.json")"; then
    printf 'lake-manifest.json of %s lists a package without an exact git revision\n' "$checkout" >&2
    return 1
  fi
  while IFS=$'\t' read -r name rev; do
    [[ -n "$name" ]] || continue
    verify_checkout "$checkout/.lake/packages/$name" "$rev" "lake package $name" || return 1
  done <<<"$listing"
}
