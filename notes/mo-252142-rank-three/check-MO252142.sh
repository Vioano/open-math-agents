#!/usr/bin/env bash
# Run from OpenMath, or set OMA_FC to the pinned formal-conjectures checkout.
set -eo pipefail
solution_dir="$(cd "$(dirname "$0")" && pwd)"
if [[ -f "$solution_dir/../lean-env.sh" ]]; then
  cd "$solution_dir/.."
  source lean-env.sh
else
  : "${OMA_FC:?Set OMA_FC to the pinned formal-conjectures checkout}"
  OMA_CHECKOUT="${OMA_CHECKOUT:-$(git -C "$solution_dir" rev-parse --show-toplevel)}"
fi
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
mkdir -p "$build_dir/OMAStatements"
# Use the reviewed problem statement unmodified, even with a sparse checkout.
git -C "$OMA_CHECKOUT" show HEAD:statements/mo-252142.lean > "$build_dir/OMAStatements/S_mo_252142.lean"
cd "$OMA_FC"
lake env lean --root="$build_dir" -o "$build_dir/OMAStatements/S_mo_252142.olean" \
  "$build_dir/OMAStatements/S_mo_252142.lean"
lake env lean --root="$solution_dir" -o "$build_dir/MO252142.olean" "$solution_dir/MO252142.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2"' sh "$build_dir" "$solution_dir/MO252142Upstream.lean"
