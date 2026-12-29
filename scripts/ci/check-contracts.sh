#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# Hold this repository to its Must and Trust contracts.
#
# Runs the `run:` line of every contract in the Mustfile and the Trustfile, so
# the contracts are their own and only list. A contract that does not hold
# fails the run, unless known-breaches.tsv beside this script's contracts names
# it. That entry must have a reason and a date, which is the last day it
# counts. An entry for a contract that holds, or that does not exist, fails
# too, so the list cannot outlive its reasons.
#
# Usage: check-contracts.sh [--list] [must | trust | ID]...
#   ID is a whole name (`license-present`) or a number (`T010`).
#
# FAKE_DATE sets today's date. Exit codes: 0 all hold or are known breaches in
# date, 1 not so, 2 the contracts cannot be read or nothing was asked.
set -euo pipefail
export TZ=UTC

list=
[ "${1:-}" != --list ] || { list=1; shift; }
cd "$(git rev-parse --show-toplevel)"
folder=.machine_readable/contractiles
breaches=$folder/known-breaches.tsv
today=${FAKE_DATE:-$(date +%F)}

# "<file> <id> <run>", with tabs. A contract without a `run:` has an empty one.
contracts=$(awk '
    function give() { if (id != "") print kind "\t" id "\t" run; id = ""; run = "" }
    FNR == 1 { give(); kind = FILENAME ~ /Mustfile/ ? "must" : "trust" }
    /^##? |^@/ { give() }
    /^### / { give(); id = $2 }
    /^- run: / && id != "" {
        run = substr($0, 8)
        if (run ~ /^".*"$/) run = substr(run, 2, length(run) - 2)
    }
    END { give() }
' "$folder/must/Mustfile.a2ml" "$folder/trust/Trustfile.a2ml")
[ -n "$contracts" ] || { echo "no contracts found in $folder" >&2; exit 2; }

wrong=$(awk -F '\t' '$3 == "" { print $2 " has no run line" } seen[$2]++ { print $2 " is there twice" }' <<<"$contracts")
[ -z "$wrong" ] || { echo "$wrong" >&2; exit 2; }

# Narrow the list to what was asked for. A name that selects nothing is wrong.
if [ $# -gt 0 ]; then
    chosen=
    for name in "$@"; do
        found=$(awk -F '\t' -v name="$name" \
            '$1 == name || $2 == name || index($2, name "-") == 1 && name ~ /^T[0-9]+$/' <<<"$contracts")
        [ -n "$found" ] || { echo "no contract is called $name" >&2; exit 2; }
        chosen+=$found$'\n'
    done
    contracts=${chosen%$'\n'}
fi
if [ -n "$list" ]; then cut -f2 <<<"$contracts"; exit; fi

# The reason and the date of a known breach, if there is one.
known() { awk -F '\t' -v id="$1" '!/^#/ && $1 == id { print $2 "\t" $3 }' "$breaches"; }

bad=$(awk -F '\t' '!/^#/ && NF && (NF != 3 || $2 !~ /^20[0-9][0-9]-[01][0-9]-[0-3][0-9]$/ || $3 !~ /[^ ]/)' "$breaches")
[ -z "$bad" ] || { printf '%s: not "ID, expires_at, reason":\n%s\n' "$breaches" "$bad" >&2; exit 2; }
failed=0 held=0 open=0
if [ $# -eq 0 ]; then
    while IFS=$'\t' read -r id _; do
        cut -f2 <<<"$contracts" | grep -qxF -- "$id" ||
            { echo "FAIL $breaches names $id, which is no contract"; failed=1; }
    done < <(grep -vE '^(#|$)' "$breaches" || true)
fi

while IFS=$'\t' read -r _ id run <&3; do
    entry=$(known "$id")
    if output=$(bash -c "$run" 2>&1 </dev/null); then
        if [ -n "$entry" ]; then
            echo "FAIL $id holds again: take it out of $breaches"
            failed=1
        else
            echo "ok   $id"
            held=$((held + 1))
        fi
    elif [ -n "$entry" ] && [[ ! $today > ${entry%%$'\t'*} ]]; then
        echo "OPEN $id is broken, known until ${entry%%$'\t'*}: ${entry#*$'\t'}"
        open=$((open + 1))
    else
        [ -z "$entry" ] || echo "FAIL $id: its entry in $breaches ended on ${entry%%$'\t'*}"
        [ -n "$entry" ] || echo "FAIL $id"
        tail -n 20 <<<"$output" | sed 's/^/     /'
        failed=1
    fi
done 3<<<"$contracts"
echo "$held held, $open known breaches"
exit "$failed"
