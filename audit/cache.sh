#!/bin/bash
set -euo pipefail
source audit/env.sh
mods=$(for n in "${names[@]}"; do cat "$base/original/YangMills/$n.lean"; done | cat - *.lean | awk '/^(public )?import Mathlib/{print $NF}' | sort -u)
cd "$base/mathlib"
lib=.lake/build/lib/lean
mkdir -p "$lib/Cache" .lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic
(cd .lake/packages/batteries && lean -o "$lib/Batteries/Tactic/OpenPrivate.olean" Batteries/Tactic/OpenPrivate.lean)
for n in Lean Cli Infra IO Hashing Requests Marker Query Warning; do lean -o "$lib/Cache/$n.olean" "Cache/$n.lean"; done
lean --run Cache/Main.lean --repo=leanprover-community/mathlib4 get $mods $(cat ../imports)
