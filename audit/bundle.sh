#!/bin/bash
set -euo pipefail
source audit/env.sh
python3 audit/bundle.py "$@"
case "${!#}" in
  Matched) cmp "$out/Audit.lean" audit/Audit.lean ;;
  ComplexForm) cmp "$out/Audit.lean" audit/ContinuumAudit.lean ;;
esac
cd "$out"
sha256sum Audit.lean
lean -j2 -DmaxHeartbeats=0 -DmaxRecDepth=4096 -o Audit.olean Audit.lean | tee Audit.txt
count=$(grep -c '^#print axioms' Audit.lean)
test "$count" = "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' Audit.txt)"
if grep -Eq 'sorryAx|declaration uses .sorry.' Audit.txt; then exit 1; fi
echo "Checked $count axiom lists."
leanchecker -v Audit
echo 'Lean kernel replay completed.'
