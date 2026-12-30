#!/bin/sh
# SPDX-License-Identifier: MPL-2.0
# Cargo starts what it built with this (.cargo/config.toml). Tests and benchmarks,
# which cargo keeps in `deps`, may start provers without the sandbox; the echidna of
# `cargo run` may not.
case $1 in
*/deps/*)
    : "${ECHIDNA_SANDBOX=none}"
    export ECHIDNA_SANDBOX
    ;;
esac
exec "$@"
