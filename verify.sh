#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Run with matching Mathlib compiled and on LEAN_PATH.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean --version | grep -F 'version 4.33.1,'
sha256sum M3.lean
python3 -B - <<'PY'
from pathlib import Path
from hashlib import sha256
import re
spec = Path("statement.lean").read_bytes()
if sha256(spec).hexdigest() != "e05fac5a640d0343137309a0a48d12122919a681bf7e7aa1b4dc8654c9084d70":
    raise SystemExit("Unexpected statement file")
src = Path('M3.lean').read_bytes()
if not src.startswith(spec.rsplit(b"end M3",1)[0].rstrip() + b"\n"):
    raise SystemExit("Definition prefix mismatch")
if re.search(rb'\b(sorry|admit|unsafe|axiom|native_decide|extern|implemented_by|sorryAx|run_tac|run_cmd|meta)\b',src):
    raise SystemExit("Unexpected token, inspect source")
print("Definition prefix and token check passed.")
PY
log="$(mktemp)"
trap 'rm -f -- "$log"' EXIT
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false M3.lean 2>&1 | tee "$log"
if grep -Eq 'sorryAx|error|warning:' "$log"; then exit 1; fi
for thm in detector recover field_bound Plane.deletion \
           Plane.placement Plane.clean_drawing Plane.product_sum Plane.count_formula \
           Plane.exact_main Plane.minima Plane.crosses_iff Plane.unique_hit \
           Plane.no_common_interior Plane.affine_deletion Plane.affine_exact Plane.segment_formula \
           Plane.crossing_formula Plane.lower_from_route local_test all_rows \
           orthogonal free_grid Plane.fit_three Plane.two_count
do
    grep -Fqx "'M3.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
done
echo '24 axiom reports checked. Lean checks passed.'
