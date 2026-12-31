#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Optional second pass. Recheck the new constants with Lean's own leanchecker.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean --version | grep -F 'version 4.33.1,'
sha256sum M3.lean
out=$(mktemp -d)
trap 'rm -f -- "$out/M3.olean" "$out/M3.olean.private" "$out/M3.olean.server" "$out/M3.ir"; rmdir -- "$out"' EXIT
export LEAN_NUM_THREADS=1
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false -o "$out/M3.olean" M3.lean
test -s "$out/M3.olean"
wc -c "$out/M3.olean"
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v M3
echo "leanchecker finished for M3."
