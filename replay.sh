#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lean -DwarningAsError=true CheckTransitivity.lean
lean -DwarningAsError=true CheckEq11.lean
lean -DwarningAsError=true Shear.lean
for file in OneSided/*.lean; do
  mod=${file%.lean}
  leanchecker -v "${mod//\//.}"
done
leanchecker -v SmoothDynamics.JacobianDistortion
if [[ ${1:-} == --vendor ]]; then
  while read -r _ file; do
    [[ $file == *.lean ]] || continue
    mod=${file%.lean}
    leanchecker -v "${mod//\//.}"
  done < Vendor/SHA256SUMS
fi
