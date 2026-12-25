#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Refuse open holes and undefined names in an Idris2 package.
#
# Idris2 0.8.0 exits 0, and prints nothing, for `p = ?hole` and for a type
# signature with no definition; `:total` even calls both total. The `:m`
# command lists both kinds, so ask it for every module of the package.
#
# Usage: check-idris2-holes.sh <package-dir>...
# Each package must type-check first; this script does not replace that.
set -euo pipefail

[ "$#" -gt 0 ] || { echo "usage: $0 <package-dir>..." >&2; exit 2; }

status=0
for pkg in "$@"; do
  count=0
  while IFS= read -r -d '' file; do
    rel="${file#"$pkg"/}"
    count=$((count + 1))
    out="$(cd "$pkg" && printf ':m\n:q\n' | idris2 --no-banner --no-color --find-ipkg "$rel" 2>&1)" || true
    # Fail closed: a file that did not load answers "No holes" from Main.
    if printf '%s\n' "$out" | grep -q 'Error' \
       || ! printf '%s\n' "$out" | grep -qE '> No holes$' \
       || printf '%s\n' "$out" | grep -qE '^Main> No holes$'; then
      echo "FAIL open hole, undefined name or load error: $pkg/$rel"
      printf '%s\n' "$out" | sed 's/^/    /'
      status=1
    fi
  done < <(find "$pkg" -name '*.idr' -not -path '*/build/*' -print0 | sort -z)
  if [ "$count" -eq 0 ]; then
    echo "FAIL no Idris2 modules under $pkg"
    status=1
  else
    echo "$pkg: $count modules queried for holes and undefined names"
  fi
done
exit "$status"
