#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${REPLAY_THREADS:-1}"
case "${1:-}" in
  ""|--vendor) mode=all ;;
  --main) mode=main ;;
  --tests) mode=tests ;;
  --kernel) mode=kernel ;;
  *) echo 'Usage: lake env bash replay.sh [--main|--tests|--kernel|--vendor]' >&2; exit 2 ;;
esac
(cd Vendor && sha256sum -c SHA256SUMS)
python3 compat/prepare_gromov.py --check
if [[ "$mode" == main ]]; then
  for file in CheckManifold.lean CheckClassical.lean CheckTheoremA.lean CheckGromov.lean CheckJordanIntegration.lean BoundaryAudit.lean; do
    printf '\nChecking %s\n' "$file"
    lean -DwarningAsError=true "$file"
  done
  lean -DwarningAsError=true --run ProofFootprint.lean
  exit 0
fi
if [[ "$mode" != kernel ]]; then
  lean -DwarningAsError=true --run RawAudit.lean
  for file in Check*.lean Shear.lean Audit.lean BoundaryAudit.lean; do
    printf '\nChecking %s\n' "$file"
    lean -DwarningAsError=true "$file"
  done
fi
if [[ "$mode" != tests ]]; then
  lean -DwarningAsError=true --run ProofFootprint.lean
  lean -DwarningAsError=true --run ReplayClosure.lean OneSided
fi
