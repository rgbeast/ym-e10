#!/bin/bash
set -euo pipefail
source audit/env.sh
root=$PWD
cd "$base/original"
sed 's/\.orig$//' "$root/interfaces.sha256" | (cd YangMills && sha256sum -c -)
lean --version
more=()
if [[ ${1:-YangMills/Phases} != YangMills/Phases ]]; then
  mapfile -t more < <(awk -v target="$1" '{print} $0==target {exit}' ../deps)
fi
for n in "${names[@]/#/YangMills/}" "${more[@]}"; do
 if test -f "$out/$n.olean"; then continue; fi
 mkdir -p "$out/$(dirname "$n")"
 echo "$n"
 lean -j2 -DmaxHeartbeats=0 -DmaxRecDepth=4096 -o "$out/$n.olean" "$n.lean"
done
