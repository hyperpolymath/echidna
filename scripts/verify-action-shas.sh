#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# Every commit that a workflow pins an action to exists in that action's
# repository. A made-up SHA looks like a pin and stops the workflow.
#
# Asks the server for the commit itself. ACTION_HOST is where the repositories
# are (https://github.com).
#
# Exit codes: 0 all exist, 1 one is FAKE, 2 the server gave no answer.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export ACTION_HOST=${ACTION_HOST:-https://github.com} GIT_TERMINAL_PROMPT=0

one() {
    local scratch answer
    scratch=$(mktemp -d)
    trap 'rm -rf -- "$scratch"' RETURN
    git init -q --bare "$scratch"
    for wait in 0 2 5; do
        sleep "$wait"
        if answer=$(git -C "$scratch" fetch -q --depth 1 --filter=tree:0 "$ACTION_HOST/$1" "$2" 2>&1); then
            [ "$(git -C "$scratch" cat-file -t FETCH_HEAD)" = commit ] && echo "ok $1 $2" || echo "FAKE $1 $2: no commit"
            return
        fi
        case $answer in *"not our ref"* | *"couldn't find remote ref"*) echo "FAKE $1 $2" && return ;; esac
    done
    echo "UNKNOWN $1 $2: $(tail -n 1 <<<"$answer")"
}
export -f one

pins=$("$here/ci/check-action-pins.sh" --print)
answers=$(xargs -P 8 -L 1 bash -c 'one "$@"' _ <<<"$pins")
sort <<<"$answers"
[ "$(wc -l <<<"$answers")" -eq "$(wc -l <<<"$pins")" ] || exit 2
! grep -q '^FAKE' <<<"$answers" || exit 1
! grep -q '^UNKNOWN' <<<"$answers" || exit 2
