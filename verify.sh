#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
report=$(lake env lean -DwarningAsError=true MaxWidth.lean)
printf '%s\n' "$report"
for name in Net.sharp lower exact_corner trimmed narrow_second no_least_pair five Net.robust Net.robust_skip
do
  printf '%s\n' "$report" | grep -Fxq "'MaxWidth.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' MaxWidth.lean MaxWidth/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'Nine declarations checked. Only the three listed standard axioms occur.'
