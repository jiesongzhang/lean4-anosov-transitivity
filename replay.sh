#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lean -DwarningAsError=true CheckTransitivity.lean
lean -DwarningAsError=true CheckDirectMixing.lean
lean -DwarningAsError=true CheckAtlas.lean
lean -DwarningAsError=true CheckBlockCharts.lean
lean -DwarningAsError=true CheckEq11.lean
lean -DwarningAsError=true Shear.lean
modules=()
for file in OneSided/*.lean; do
  mod=${file%.lean}
  modules+=("${mod//\//.}")
done
modules+=(SmoothDynamics.JacobianDistortion SmoothDynamics.StableGraph SmoothDynamics.BallVolume)
if [[ ${1:-} == --vendor ]]; then
  while read -r _ file; do
    [[ $file == *.lean ]] || continue
    mod=${file%.lean}
    modules+=("${mod//\//.}")
  done < Vendor/SHA256SUMS
fi
printf '%s\n' "${modules[@]}" | xargs -n 1 -P "${REPLAY_JOBS:-1}" leanchecker -v
