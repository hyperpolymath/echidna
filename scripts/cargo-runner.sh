#!/bin/sh
# SPDX-License-Identifier: MPL-2.0
# Cargo starts what it built with this (.cargo/config.toml). Tests and benchmarks,
# which cargo puts straight into `deps`, may start provers without the sandbox; the
# echidna of `cargo run` may not.
directory=${1%/*}
if [ "${directory##*/}" = deps ]; then
    : "${ECHIDNA_SANDBOX=none}"
    export ECHIDNA_SANDBOX
fi
exec "$@"
