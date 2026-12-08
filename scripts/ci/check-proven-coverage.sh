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
