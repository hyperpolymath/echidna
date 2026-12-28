#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
set -euo pipefail

manifest=${1:-.proven/coverage.tsv}
awk -F '\t' '
    { sub(/\r$/, "") }
    /^[[:space:]]*(#|$)/ { next }
    {
        rows++
        if (NF != 4 || $1 !~ /[^[:space:]]/ || $2 != "covered" ||
            $3 !~ /[^[:space:]]/ || $4 !~ /[^[:space:]]/) {
            printf "%s:%d: expected a covered ID, language and reference (ID=%s, status=%s)\n",
                FILENAME, FNR, $1, $2 > "/dev/stderr"
            bad = 1
        }
    }
    END {
        if (!rows) {
            print "Coverage manifest has no IDs" > "/dev/stderr"
            exit 1
        }
        if (bad) exit 1
        print "ok 1 - every listed Proven coverage ID is covered"
    }
' "$manifest"

# A row that points at nothing covers nothing.
awk -F '\t' '{ sub(/\r$/, "") } !/^[[:space:]]*(#|$)/ { print $1 "\t" $4 }' "$manifest" |
    while IFS=$'\t' read -r id ref; do
        if ! git ls-files --error-unmatch -- "$ref" >/dev/null 2>&1; then
            printf '%s: %s refers to %s, which is not a file of this repository\n' \
                "$manifest" "$id" "$ref" >&2
            exit 1
        fi
    done
echo "ok 2 - every reference is a file of this repository"
