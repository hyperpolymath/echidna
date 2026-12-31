#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Controls for check-proven-coverage.sh: each wrong manifest must be refused.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
bad=0

try() { # WANTED STATUS, WHAT, ROWS (with \t and \n)
    local code=0
    printf '# id\tstatus\tlanguage\tref\n%b' "$3" > "$t/manifest.tsv"
    bash scripts/ci/check-proven-coverage.sh "$t/manifest.tsv" > "$t/said" 2>&1 || code=$?
    if [[ $code = "$1" ]]; then
        echo "ok - $2"
    else
        echo "FAIL - $2: status $code, not $1"
        cat "$t/said"
        bad=1
    fi
}

good='UT\tcovered\trust\tCargo.toml\n'
why='CI runners have no power meter'
try 0 'a covered row' "$good"
try 0 'a row that does not apply, with its reason' "${good}B-ENG\tna\t-\t$why\n"
grep -qx "# B-ENG does not apply: $why" "$t/said" || { echo "FAIL - the reason is not shown"; bad=1; }
try 1 'nothing' ''
try 1 'nothing but what does not apply' "B-ENG\tna\t-\t$why\n"
try 1 'a planned row' "${good}B-ENG\tplanned\t-\ts4 sweep 4, all 18 plus extras\n"
try 1 'a reference to no file' 'UT\tcovered\trust\tno/such/file.rs\n'
try 1 'a covered row without a language' 'UT\tcovered\t-\tCargo.toml\n'
try 1 'a missing column' "${good}UT\tcovered\trust\n"
for reason in '' ' ' 'n/a' 'TODO' 'no power meter' 'later               '; do
    try 1 "the reason '$reason'" "${good}B-ENG\tna\t-\t$reason\n"
done
try 1 'a language for what does not apply' "${good}B-ENG\tna\trust\t$why\n"
exit "$bad"
