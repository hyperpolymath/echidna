#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell
# Fetch what scripts/grade-receipt.sh needs on a CI runner, each checked by
# digest: the four standards files of the shared receipt generator at the
# commit grade-receipt.sh pins (it checks their sha256 again before sourcing
# them), bun for the pinned reader (the version and digest mise.lock pins),
# and a clone of agda-stdlib at the commit meta-checker/agda-stdlib.pin names.
#
#   bash scripts/ci/fetch-receipt-tools.sh DIR
#
# Prints the environment for grade-receipt.sh, and appends it to GITHUB_ENV and
# GITHUB_PATH on a runner.
set -Eeuo pipefail
trap 'echo "::error::receipt tools not fetched; receipt check NOT RUN"; exit 2' ERR

dir=${1:?usage: fetch-receipt-tools.sh DIR}
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
mkdir -p "$dir"
dir=$(cd -- "$dir" && pwd)

standards_commit=$(sed -n 's/^STANDARDS_COMMIT=\([0-9a-f]\{40\}\)$/\1/p' "$repo_root/scripts/grade-receipt.sh")
[[ -n "$standards_commit" ]]
while IFS='|' read -r path digest; do
  mkdir -p "$dir/standards/$(dirname "$path")"
  curl --proto '=https' --proto-redir '=https' --tlsv1.2 --fail --silent --show-error --location --retry 3 --output "$dir/standards/$path" \
    "https://raw.githubusercontent.com/metadatastician/standards/$standards_commit/$path"
  printf '%s  %s\n' "$digest" "$dir/standards/$path" | sha256sum --check --quiet
done < <(sed -n "s/^  '\([^|']*\)|\([0-9a-f]\{64\}\)'$/\1|\2/p" "$repo_root/scripts/grade-receipt.sh")

# bun 1.3.14, linux-x64, as mise.lock pins it.
bun_url=https://github.com/oven-sh/bun/releases/download/bun-v1.3.14/bun-linux-x64.zip
bun_sha=951ee2aee855f08595aeec6225226a298d3fea83a3dcd6465c09cbccdf7e848f
curl --proto '=https' --proto-redir '=https' --tlsv1.2 --fail --silent --show-error --location --retry 3 --output "$dir/bun.zip" "$bun_url"
printf '%s  %s\n' "$bun_sha" "$dir/bun.zip" | sha256sum --check --quiet
unzip -q -o "$dir/bun.zip" -d "$dir"
"$dir/bun-linux-x64/bun" --version

pin=$(tr -d '\n' < "$repo_root/meta-checker/agda-stdlib.pin")
[[ "$pin" =~ ^[0-9a-f]{40}$ ]]
git init -q "$dir/agda-stdlib"
git -C "$dir/agda-stdlib" remote add origin https://github.com/agda/agda-stdlib.git
git -C "$dir/agda-stdlib" fetch -q --depth 1 origin "$pin"
git -C "$dir/agda-stdlib" -c advice.detachedHead=false checkout -q FETCH_HEAD

# The clone must hold the very sources Agda checked: those of the pinned
# archive that setup-agda.sh unpacked (the first line of its libraries file).
if [[ -n "${AGDA_LIBRARIES_FILE:-}" ]]; then
  archive_lib=$(dirname "$(head -n 1 "$AGDA_LIBRARIES_FILE")")
  diff -r "$archive_lib/src" "$dir/agda-stdlib/src"
  echo "agda-stdlib clone src/ matches the pinned archive at $archive_lib"
fi

printf 'ECHIDNA_STANDARDS=%s\nAGDA_STDLIB_CLONE=%s\n' "$dir/standards" "$dir/agda-stdlib"
if [[ -n "${GITHUB_ENV:-}" && -n "${GITHUB_PATH:-}" ]]; then
  printf 'ECHIDNA_STANDARDS=%s\nAGDA_STDLIB_CLONE=%s\n' "$dir/standards" "$dir/agda-stdlib" >> "$GITHUB_ENV"
  printf '%s\n' "$dir/bun-linux-x64" >> "$GITHUB_PATH"
fi
