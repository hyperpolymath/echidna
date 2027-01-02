#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
#
# Controls for the Must and Trust contracts: each one is broken on purpose in a
# scratch copy of this repository, and its check must notice. A contract whose
# check cannot fail promises nothing. The runner's own rules are tried as well.
#
# Needs no network: the scratch copy has its own `origin`, and `gh` is replaced.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@example.invalid
export GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@example.invalid
bad=0
fail() { echo "FAIL $*"; bad=1; }

# The files as they are here, committed or not, in a repository of their own.
copy=$t/copy
mkdir "$copy"
git ls-files -z | while IFS= read -r -d '' f; do [ ! -e "$f" ] || printf '%s\0' "$f"; done |
    tar --null -T - -cf - | tar -xf - -C "$copy"
cd "$copy"
git init -q -b main . && git add -Af . && git commit -q -m start
version=$(grep -m1 '^version = ' Cargo.toml | cut -d'"' -f2)
git tag -a "v$version" -m v
git clone -q --bare . "$t/origin" && git remote add origin "$t/origin"

# A stand-in for GitHub's answer whether a signature is valid.
mkdir "$t/bin"
printf '#!/bin/sh\ncat "%s"\n' "$t/verified" > "$t/bin/gh" && chmod +x "$t/bin/gh"
export PATH=$t/bin:$PATH
echo true > "$t/verified"

# Stand-ins for the repositories of the actions: any commit asked for is there
# if it was made here.
host=$t/host
mkdir -p "$host/o"
git init -q --bare "$host/o/action" && git -C "$host/o/action" config uploadpack.allowAnySHA1InWant true
real=$(git -C "$host/o/action" commit-tree -m x "$(git -C "$host/o/action" mktree </dev/null)")
export ACTION_HOST=file://$host

runner() { bash scripts/ci/check-contracts.sh "$@"; }
restore() { git reset -q --hard start && git clean -qfd && echo true > "$t/verified"; }
git tag start

# Small ways to break something.
append() { printf '%s\n' "$2" >> "$1"; }
content() { printf '%s\n' "$2" > "$1"; }
# The scratch copy with one workflow, which uses one action at this commit.
one_action() {
    git rm -qr --cached .github/workflows
    git clean -qfdx .github/workflows
    mkdir -p .github/workflows
    printf 'jobs:\n  a:\n    steps:\n      - uses: o/action@%s\n' "$1" > .github/workflows/a.yml
    git show start:.github/workflows/actions.lock > .github/workflows/actions.lock
    git add -A
}

# How to break each contract: `breaks ID command...` runs in the scratch copy.
tried=
breaks() {
    local id=$1
    shift
    tried+="$id "
    runner "$id" > "$t/out" 2>&1 || [ "${known:-}" = "$id" ] || fail "$id does not hold before: $(cat "$t/out")"
    "$@"
    if [ -z "$(git status --porcelain)" ] && [ "$(cat "$t/verified")" = true ]; then
        fail "$id: this control changes nothing any more: $*"
        return
    fi
    if runner "$id" > "$t/out" 2>&1; then fail "$id does not notice: $*"; else
        grep -q "^FAIL $id" "$t/out" && echo "ok   $id notices: $(cut -c1-90 <<<"$*")" || fail "$id fails otherwise: $(cat "$t/out")"
    fi
    restore
}

lock=.github/workflows/actions.lock
breaks license-present rm LICENSE
breaks readme-present rm -f README.adoc README.md
# In two parts, or this file would break the contract itself.
breaks no-hardcoded-paths append scripts/demo-proof.sh 'cd /var/mnt''/eclipse/x'
breaks no-hardcoded-paths append src/rust/lib.rs '// /home''/hyper/x'
breaks no-dockerfiles touch Dockerfile
breaks no-makefiles touch Makefile
breaks T001 content LICENSE 'All rights reserved'
breaks T002 touch credentials.json
breaks T003 content src/rust/new.rs 'fn f() {}'
# T010 may be a known breach while the HEAD of main is unsigned: without
# its entry, and with GitHub saying unsigned or nothing, it must fail.
ledger=.machine_readable/contractiles/known-breaches.tsv
if grep -q '^T010' "$ledger"; then
    known=T010 breaks T010 bash -c 'sed -i "/^T010/d" "$1"; printf false > "$2"' _ "$ledger" "$t/verified"
    known=T010 breaks T010 bash -c 'sed -i "/^T010/d" "$1"; : > "$2"' _ "$ledger" "$t/verified"
else
    breaks T010 content "$t/verified" false
    breaks T010 content "$t/verified" ''
fi
breaks T011 sed -i 's/^version = .*/version = "99.0.0"/' Cargo.toml
breaks T012 content "$t/verified" false
breaks T020 sed -i 's|uses: actions/checkout@[^ ]*|uses: actions/checkout@main|' .github/workflows/rust-ci.yml
breaks T020 sed -i '/^    .actions.checkout@/,/repo_id/s/commit: .*/commit: none/' "$lock"
breaks T020 sed -i '/rust-ci.yml.:/,/^    .\.github/{/actions.checkout/d}' "$lock"
breaks T022 git rm -q --cached Cargo.lock
breaks T024 append scripts/demo-proof.sh 'curl https://example.invalid/x | ba''sh'
breaks T030 sed -i '/axiom_tracker\|AxiomTracker/d' src/rust/dispatch.rs
breaks T031 sed -i 's/ConfidenceFP\|Fin 10000/Double/g' src/abi/EchidnaABI/TacticRecord.idr
breaks T041 sed -i 's/blake3::\|[Ss]hake3/md5/g' src/rust/integrity/*.rs
breaks T050 sed -i 's/^%default total/-- %default total/' src/abi/EchidnaABI/Gnn.idr
breaks T051 append src/abi/EchidnaABI/Gnn.idr 'x = believe_me y -- a comment does not hide it'
breaks T052 sed -i '/^  pull_request:/d' .github/workflows/idris2-abi-ci.yml
breaks T052 rm .github/workflows/idris2-abi-ci.yml

# T021 against a repository made here: a commit that exists, one that does not,
# and a server that is not there.
tried+='T021 '
one_action "$real"
runner T021 > "$t/out" 2>&1 || fail "T021 refuses a real commit: $(cat "$t/out")"
if ACTION_HOST=file://$t/nowhere runner T021 > "$t/out" 2>&1; then fail 'T021 takes silence for yes'; else
    grep -q 'UNKNOWN' "$t/out" && echo 'ok   T021 does not take silence for yes' || fail "T021: $(cat "$t/out")"
fi
restore
one_action "${real:0:39}$([ "${real:39}" = 0 ] && echo 1 || echo 0)"
if runner T021 > "$t/out" 2>&1; then fail 'T021 takes a made-up commit'; else
    grep -q 'FAKE o/action' "$t/out" && echo 'ok   T021 notices a made-up commit' || fail "T021: $(cat "$t/out")"
fi
restore

# T023 is a known breach: without its entry it fails.
ledger=.machine_readable/contractiles/known-breaches.tsv
if grep -q '^T023' "$ledger"; then
    known=T023 breaks T023 sed -i '/^T023/d' "$ledger"
else
    breaks T023 append Containerfile 'FROM example.invalid/x:latest'
fi

# T040 runs the sandbox tests, and these try every attack without the sandbox.
tried+='T040 '
for id in $(runner --list); do
    case " $tried" in *" $id "* | *" ${id%%-*} "*) ;; *) fail "$id has no control here" ;; esac
done

# The runner. `says CODE TEXT [ID]` looks at its answer after something changed.
says() {
    local code=0
    runner "${@:3}" > "$t/out" 2>&1 || code=$?
    if [ "$code" = "$1" ] && grep -qF -- "$2" "$t/out"; then echo "ok   runner: $2"; else
        fail "runner: wanted $1 and '$2', got $code: $(cat "$t/out")"
    fi
    restore
}
must=.machine_readable/contractiles/must/Mustfile.a2ml
trust=.machine_readable/contractiles/trust/Trustfile.a2ml
entry() { append "$ledger" "$1"$'\t'"$2"$'\t'"$3"; }
# Only one contract, to see the whole list checked against the breaches.
only_one() {
    printf '### license-present\n- run: true\n' > "$must"
    : > "$trust"
    : > "$ledger"
}

entry license-present 2027-01-31 why
says 1 'holds again' license-present
rm LICENSE
entry license-present 2027-01-31 why
FAKE_DATE=2027-01-31 says 0 'is broken, known until 2027-01-31: why' license-present
rm LICENSE
entry license-present 2027-01-31 why
FAKE_DATE=2027-02-01 says 1 'ended on 2027-01-31' license-present
entry license-present soon why
says 2 'not "ID, expires_at, reason"' license-present
entry license-present 2027-01-31 ' '
says 2 'not "ID, expires_at, reason"' license-present
sed -i '/^- run: test -f LICENSE/d' "$must"
says 2 'license-present has no run line' license-present
printf '\n### license-present\n- run: true\n' >> "$trust"
says 2 'license-present is there twice' license-present
: > "$must"
: > "$trust"
says 2 'no contracts found' license-present
says 2 'no contract is called T099' T099
only_one
entry T999-gone 2027-01-31 why
says 1 'names T999-gone, which is no contract'
only_one
says 0 '1 held, 0 known breaches'

[ "$bad" = 0 ] && echo 'every contract notices when it is broken'
exit "$bad"
