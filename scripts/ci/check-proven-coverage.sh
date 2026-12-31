#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Every ID of the coverage manifest is covered by a file of this repository, or does
# not apply here for a reason that it states. The rule for a reason is that of the
# estate's kit (hyperpolymath/proven-tests-and-benches, kit/check-coverage.sh).
set -euo pipefail

manifest=${1:-.proven/coverage.tsv}
awk -F '\t' '
    BEGIN {
        split("n/a na none todo tbd tba later later. - n.a. not-applicable", words, " ")
        for (i in words) placeholder[words[i]]
    }
    function wrong(what) {
        printf "%s:%d: %s (ID=%s, status=%s)\n", FILENAME, FNR, what, $1, $2 > "/dev/stderr"
        bad = 1
    }
    { sub(/\r$/, "") }
    /^[[:space:]]*(#|$)/ { next }
    {
        rows++
        if ($2 == "na") {
            reason = $4
            gsub(/^[[:space:]]+|[[:space:]]+$/, "", reason)
            if (NF != 4 || $1 !~ /[^[:space:]]/ || $3 != "-" || length(reason) < 20 ||
                tolower(reason) in placeholder) {
                wrong("expected an ID that does not apply, `-` and a reason of at least 20 characters")
            } else {
                print "# " $1 " does not apply: " reason
            }
        } else if (NF != 4 || $1 !~ /[^[:space:]]/ || $2 != "covered" ||
            $3 !~ /[^[:space:]]/ || $3 == "-" || $4 !~ /[^[:space:]]/) {
            wrong("expected a covered ID, language and reference")
        } else {
            covered++
        }
    }
    END {
        if (!covered) {
            print "Coverage manifest has no covered IDs" > "/dev/stderr"
            exit 1
        }
        if (bad) exit 1
        print "ok 1 - every listed Proven coverage ID is covered or does not apply"
    }
' "$manifest"

# A row that points at nothing covers nothing.
awk -F '\t' '{ sub(/\r$/, "") } !/^[[:space:]]*(#|$)/ && $2 == "covered" { print $1 "\t" $4 }' "$manifest" |
    while IFS=$'\t' read -r id ref; do
        if ! git ls-files --error-unmatch -- "$ref" >/dev/null 2>&1; then
            printf '%s: %s refers to %s, which is not a file of this repository\n' \
                "$manifest" "$id" "$ref" >&2
            exit 1
        fi
    done
echo "ok 2 - every reference is a file of this repository"
