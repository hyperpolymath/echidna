#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Every web page of echidna is free of violations that axe-core finds: WCAG 2.x A and
# AA and its best practices, in light and in dark, on a wide and on a narrow screen.
#
#   check-accessibility.sh [PAGE...]
#
# With no PAGE, the pages kept in the repository are checked. The website is built from
# site/, so pages.yml passes its built pages, with SITE_ROOT naming the directory they
# were built into: links that start with "/" are then read from there.
#
# Needs Chrome or Chromium (CHROME names it), curl and jq. Nothing is installed: the
# page is copied, axe is put into the copy, and Chrome prints what axe found.
set -euo pipefail

cd "$(dirname "$0")/../.."
pages=("$@")
[[ $# -gt 0 ]] || pages=(src/ui/public/index.html src/ui/public/prove.html
    echidna-playground/index.html)
chrome=${CHROME:-$(command -v google-chrome chromium chromium-browser | head -1)}
[[ -n "$chrome" ]] || { echo "no Chrome: set CHROME" >&2; exit 2; }

version=4.14.1
sha256=e6b0ce02b84d892e2e33e403485e7f3d6c29e2be6df65daf44d89ba564139745
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl --proto '=https' --proto-redir '=https' --fail --silent --show-error \
    --location --retry 3 --output "$work/axe.tgz" \
    "https://registry.npmjs.org/axe-core/-/axe-core-$version.tgz"
echo "$sha256  $work/axe.tgz" | sha256sum --check --quiet
tar -xzf "$work/axe.tgz" -C "$work" package/axe.min.js

failed=0
for page in "${pages[@]}"; do
    dir=$work/$(dirname "$page")
    mkdir -p "$dir"
    cp -r "$(dirname "$page")/." "$dir"
    # The page's own policy would keep axe out.
    copy=$dir/axe-$(basename "$page")
    sed '/http-equiv="Content-Security-Policy"/d' "$page" > "$copy"
    [[ -z "${SITE_ROOT:-}" ]] ||
        sed -i "s#\(href\|src\)=\"/#\1=\"file://$(realpath "$SITE_ROOT")/#g" "$copy"
    cat >> "$copy" <<HTML
<script src="file://$work/package/axe.min.js"></script>
<script>
addEventListener('load', () => axe.run().then(found => {
  const nodes = rule => rule.nodes.map(node => node.target.join(' '));
  const report = {
    passes: found.passes.length,
    violations: found.violations.map(rule => ({ id: rule.id, help: rule.help, at: nodes(rule) })),
  };
  document.documentElement.textContent = 'AXE' + btoa(unescape(encodeURIComponent(JSON.stringify(report)))) + 'EXA';
}));
</script>
HTML
    for scheme in light dark; do
        for size in 1280,900 360,740; do
            [[ $scheme = dark ]] && preferred=0 || preferred=1
            report=$("$chrome" --headless --no-sandbox --disable-gpu --allow-file-access-from-files \
                --blink-settings=preferredColorScheme="$preferred" "--window-size=$size" \
                --host-resolver-rules='MAP * ~NOTFOUND' --virtual-time-budget=20000 \
                --user-data-dir="$work/profile" --dump-dom "file://$copy" 2>/dev/null |
                grep -o 'AXE[A-Za-z0-9+/=]*EXA' | sed 's/^AXE//; s/EXA$//' | base64 -d) || report=
            name="$page ($scheme, $size)"
            if [[ -z "$report" || "$(jq -r '.passes // 0' <<< "$report")" -lt 5 ]]; then
                echo "$name: axe did not run"
                failed=1
            elif [[ "$(jq '.violations | length' <<< "$report")" != 0 ]]; then
                echo "$name:"
                jq -r '.violations[] | "  \(.id): \(.help)", (.at[] | "    \(.)")' <<< "$report"
                failed=1
            else
                echo "$name: ok, $(jq .passes <<< "$report") rules"
            fi
        done
    done
done
exit $failed
