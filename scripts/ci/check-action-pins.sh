#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# Every action of another repository that a workflow uses is pinned to a commit:
# by its full SHA, or by a name that actions.lock ties to one for that workflow.
# GitHub runs the commit in the lock, also when the tag has moved since: the log
# of a job says "Using locked action versions from the workflow's lockfile".
#
# Usage: check-action-pins.sh [--print]
#   --print lists "<owner>/<repo> <sha>" for every pin, once.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
folder=.github/workflows

# "<owner>/<repo>@<name> <sha>" for every record of the lock.
locked=$(awk -F "'" '
    /^dependencies:/ { on = 1; next }
    /^[^ ]/ { on = 0 }
    on && /^    '\''/ { name = $2 }
    on && /^        commit: / && $2 ~ /^sha1-[0-9a-f]+$/ && length($2) == 45 { print name, substr($2, 6) }
' "$folder/actions.lock")

# "<workflow> <owner>/<repo>@<name>" for every use that the lock knows.
listed=$(awk -F "'" '
    /^workflows:/ { on = 1; next }
    /^[^ ]/ { on = 0 }
    on && /^    '\''/ { file = $2 }
    on && /^        - / { print file, $2 }
' "$folder/actions.lock")

# "<file> <action>@<ref>"
uses=$(git ls-files -- "$folder/*.yml" "$folder/*.yaml" '.github/actions/*.yml' |
    xargs -r grep -HoE "^[[:space:]]*(-[[:space:]]+)?[\"']?uses[\"']?:[[:space:]]*[^[:space:]#]+" |
    sed -E "s/^([^:]+):.*uses[\"']?:[[:space:]]*/\1 /; s/[\"',]//g" | sort -u)
[ -n "$uses" ] || { echo "no workflow uses an action: is the pattern right?" >&2; exit 2; }

status=0
pins=$(
    while read -r file use; do
        name=${use%@*} ref=${use##*@}
        case $use in
        ./*) continue ;;
        docker://*@sha256:*) continue ;;
        esac
        repo=$(cut -d/ -f1,2 <<<"$name")
        if [[ $use == *@* && $ref =~ ^[0-9a-f]{40}$ ]]; then
            echo "$repo $ref"
        elif grep -qxF -- "$file $repo@$ref" <<<"$listed" &&
            sha=$(awk -v key="$repo@$ref" '$1 == key { print $2; ok = 1 } END { exit !ok }' <<<"$locked"); then
            echo "$repo $sha"
        else
            echo "UNPINNED $use in $file" >&2
            exit 1
        fi
    done <<<"$uses" | sort -u
) || status=1
if [ "${1:-}" = --print ]; then printf '%s\n' "$pins"; fi
exit "$status"
