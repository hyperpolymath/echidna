#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# The prover of a wave3 image proves a right goal and refuses a wrong one, in the
# sandbox and with the program that the image pinned.
#
# Usage: check-wave3-image.sh PROVER IMAGE
set -euo pipefail
[[ $# -eq 2 ]] || { echo "usage: $0 PROVER IMAGE" >&2; exit 2; }
prover=$1 image=$2
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
chmod 755 "$work"

case $prover in
tamarin)
    end=spthy
    # The key goes out in the wrong one.
    theory() {
        printf '%s\n' "theory $1" begin 'rule Make: [ Fr(~k) ] --[ Made(~k) ]-> ['"$2"' ]' \
            'lemma kept: "All k #i. Made(k) @ i ==> not (Ex #j. K(k) @ j)"' end
    }
    theory Right '' > "$work/right.$end"
    theory Wrong ' Out(~k)' > "$work/wrong.$end"
    ;;
proverif)
    end=pv
    protocol() { printf '%s\n' 'free c: channel.' 'free s: bitstring [private].' 'query attacker(s).' "process $1"; }
    protocol 0 > "$work/right.$end"
    protocol 'out(c, s)' > "$work/wrong.$end"
    ;;
scip)
    end="lp"
    problem() { printf '%s\n' Minimize ' obj: x' 'Subject To' ' c1: x >= 2' " c2: x <= $1" End; }
    problem 5 > "$work/right.$end"
    problem 1 > "$work/wrong.$end"
    ;;
twelf)
    end=elf
    judgement() { printf '%s\n' 'nat : type.' 'z : nat.' 's : nat -> nat.' "one : nat = $1."; }
    judgement 's z' > "$work/right.$end"
    judgement 's s' > "$work/wrong.$end"
    ;;
metamath)
    end=mm
    # shellcheck disable=SC2016 # `$a` is Metamath, not a variable
    database() { printf '%s\n' "\$c wff p $1\$." 'wp $a wff p $.' "th \$p wff $2 \$= wp \$."; }
    database '' p > "$work/right.$end"
    database 'q ' q > "$work/wrong.$end"
    ;;
acl2)
    end=lisp
    echo '(defthm right (equal (car (cons x y)) x))' > "$work/right.$end"
    echo '(defthm wrong (equal (car (cons x y)) y))' > "$work/wrong.$end"
    ;;
hol4)
    end=sml
    script() {
        printf '%s\n' 'open HolKernel boolLib;' "val _ = new_theory \"$1\";" \
            "val r = store_thm(\"r\", \`\`$2\`\`, REWRITE_TAC []);" 'val _ = export_theory();'
    }
    script right "!x:'a. x = x" > "$work/right.$end"
    script wrong "!x y:'a. x = y" > "$work/wrong.$end"
    ;;
*)
    echo "$prover: this image holds no prover that echidna can run, so nothing is proved"
    exit 0
    ;;
esac
chmod 644 "$work"/*

failed=0
# expect NAME STATUS EXIT
expect() {
    local name=$1 status=$2 exit_code=$3 out rc=0
    out=$(podman run --rm --security-opt 'unmask=/proc/*' -v "$work:/work:ro,Z" "$image" \
        prove "/work/$name.$end" --prover "$prover" --output json 2> "$work/said") || rc=$?
    if [[ $rc -eq $exit_code ]] &&
        jq -e --arg status "$status" '.status == $status and .trust.sandbox == "bwrap" and .trust.level >= 2' \
            <<<"$out" > /dev/null; then
        echo "ok   $prover, the $name goal: $status"
    else
        printf 'FAIL %s, the %s goal: exit %s\n%s\n' "$prover" "$name" "$rc" "$out"
        tail -n 20 "$work/said"
        failed=1
    fi
}
expect right verified 0
expect wrong failed 1
exit "$failed"
