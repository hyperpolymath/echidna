#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# The provers of a container image work in the sandbox, and are not started
# without one unless someone opts out.
#
# Usage: check-image-sandbox.sh IMAGE
#   The image's entry point is `echidna`; it holds Z3, Lean and bubblewrap.
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: $0 IMAGE" >&2; exit 2; }
image=$1
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
chmod 755 "$work"
cp tests/live_goals/tautology.smt2 "$work/right.smt2"
cp tests/live_goals/contradiction.smt2 "$work/wrong.smt2"
echo 'theorem t : 1 + 1 = 2 := rfl' > "$work/right.lean"
echo 'theorem t : 1 + 1 = 3 := rfl' > "$work/wrong.lean"
chmod 644 "$work"/*

# prove FILE PROVER [podman option]...: the answer in $out, the exit code in $rc
prove() {
    local file=$1 prover=$2
    shift 2
    rc=0
    out=$(podman run --rm "$@" -v "$work:/work:ro,Z" \
        "$image" prove "/work/$file" --prover "$prover" 2>&1) || rc=$?
}
failed=0
expect() {
    if [ "$rc" = "$1" ] && grep -qF -- "$2" <<<"$out"; then echo "ok   $3"; else
        printf 'FAIL %s: exit %s\n%s\n' "$3" "$rc" "$out"
        failed=1
    fi
}

for case in smt2:z3 lean:lean; do
    end=${case%:*} prover=${case#*:}
    for user in 0 1000; do
        prove "right.$end" "$prover" --security-opt 'unmask=/proc/*' --user "$user"
        expect 0 'Proof verified' "$prover proves a right goal in the sandbox, as user $user"
        prove "wrong.$end" "$prover" --security-opt 'unmask=/proc/*' --user "$user"
        expect 1 'verification failed' "$prover does not prove a wrong one, as user $user"
    done
    prove "right.$end" "$prover"
    expect 1 'unmask=/proc/*' "$prover is not started where no sandbox can be made"
    prove "right.$end" "$prover" -e ECHIDNA_SANDBOX=none
    expect 0 'Sandbox: none' "$prover runs without one when told to, and says so"
done
exit "$failed"
