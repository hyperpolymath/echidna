#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Breaks the code that decides whether something is proved, one spot at a time, and
# checks that the unit tests notice (cargo-mutants; the files are in .cargo/mutants.toml).
#
#   run-mutants.sh run OUT [ARGUMENTS OF CARGO MUTANTS]
#   run-mutants.sh judge SHARDS OUT...
#
# `run` writes what became of every change to OUT. With BASE set to a commit it tries
# only the lines changed since then, unless the way of testing itself changed.
#
# `judge` adds up the parts of a run. It fails if fewer than 80 % were noticed, or if
# a part or a single change is missing. A test that no longer ends counts as noticed.
# A change that does not compile is not counted; if that is said of more than five,
# and of one in five, something else is wrong, such as a full disk.
set -euo pipefail
cd "$(dirname "$0")/../.."

lines() { # FILE...
    cat "$@" | wc -l
}

run() {
    local out=$1 file code=0
    shift
    mkdir -p "$out"
    while read -r file; do
        [[ -f "$file" ]] || { echo "$file of .cargo/mutants.toml does not exist" >&2; exit 1; }
    done < <(sed -n 's/^ *"\(src\/.*\)",$/\1/p' .cargo/mutants.toml)

    if [[ -n "${BASE:-}" ]] && git diff --quiet "$BASE"...HEAD -- \
        .cargo/mutants.toml scripts/ci/run-mutants.sh .github/workflows/mutation.yml; then
        git diff "$BASE"...HEAD > "$out/changes.diff"
        set -- "$@" --in-diff "$out/changes.diff"
        touch "$out/only-changes"
    fi
    cargo mutants --list "$@" > "$out/asked.txt"
    if [[ ! -s "$out/asked.txt" ]]; then
        mkdir -p "$out/mutants.out"
        touch "$out"/mutants.out/{caught,missed,timeout,unviable}.txt
        return
    fi
    # 2: some went unnoticed; 3: some tests did not end. Both are for `judge`.
    cargo mutants --output "$out" "$@" || code=$?
    case $code in 0 | 2 | 3) ;; *) exit "$code" ;; esac
}

judge() {
    local shards=$1 first=${2:-} asked noticed missed unviable
    shift
    [[ $# = "$shards" ]] || { echo "there are $# parts of $shards" >&2; exit 1; }
    asked=$(lines "${@/%//asked.txt}")
    noticed=$(lines "${@/%//mutants.out/caught.txt}" "${@/%//mutants.out/timeout.txt}")
    missed=$(lines "${@/%//mutants.out/missed.txt}")
    unviable=$(lines "${@/%//mutants.out/unviable.txt}")
    if ((noticed + missed + unviable != asked)); then
        echo "$asked changes were to be tried; $((noticed + missed + unviable)) have a result" >&2
        exit 1
    fi
    if ((asked == 0)); then
        [[ -f "$first/only-changes" ]] || { echo "nothing was tried" >&2; exit 1; }
        echo "ok - nothing in the changed lines to try"
        return
    fi
    echo "noticed $noticed of $((noticed + missed)); $unviable more do not compile. Unnoticed:"
    sort "${@/%//mutants.out/missed.txt}"
    if ((unviable > 5 && unviable * 100 > 20 * asked)); then
        echo "not ok - too many do not compile" >&2
        exit 1
    fi
    if ((noticed * 100 < 80 * (noticed + missed))); then
        echo "not ok - fewer than 80 % were noticed" >&2
        exit 1
    fi
    echo "ok - at least 80 % were noticed"
}

case ${1:-} in
    run | judge) "$@" ;;
    *) echo "usage: $0 run OUT [ARGUMENTS] | judge SHARDS OUT..." >&2; exit 2 ;;
esac
