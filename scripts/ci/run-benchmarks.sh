#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Measures echidna, and compares the figures with those of the last runs on main.
#
#   run-benchmarks.sh KIT RESULTS [BASELINES]
#
# KIT is a checkout of hyperpolymath/proven-tests-and-benches, whose sixsigma.sh
# judges. RESULTS is the file to write. BASELINES is a directory with the results of
# earlier runs, oldest first by name; until there are ten, .proven/bench/baseline.tsv
# stands for the first.
#
# More than 50 % worse, or past a figure's own limit, fails. From 20 % worse there is
# a warning. A run in which nothing could be compared fails too.
set -euo pipefail

kit=$1 results=$2 baselines=${3:-}
here=$(cd "$(dirname "$0")/../.." && pwd)
cd "$here"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cargo fetch --locked
start=$SECONDS
CARGO_TARGET_DIR=$work/build cargo build --locked --release --bin echidna
export ECHIDNA_BUILD_SECONDS=$((SECONDS - start))

# The figures are echidna's own; what the sandbox costs depends on the kernel.
ECHIDNA_SANDBOX=none CARGO_TARGET_DIR=$work/build \
    cargo bench --locked --bench limits > "$results"
cat "$results"

mkdir "$work/baselines"
cp .proven/bench/baseline.tsv "$work/baselines/00000000-first.tsv"
if [[ -n "$baselines" ]]; then
    find "$baselines" -name '*.tsv' -exec cp {} "$work/baselines/" \;
fi
code=0
bash "$kit/benchmarks/sixsigma/sixsigma.sh" --baseline-dir "$work/baselines" "$results" || code=$?
if [[ $code = 3 ]]; then
    echo "::warning::a benchmark is 20 to 50 % worse than its last runs; see the log"
    code=0
fi
exit "$code"
