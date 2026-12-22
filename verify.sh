#!/usr/bin/env bash
# Requires Lean 4.35.0 and a matching built mathlib checkout.
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
: "${MATHLIB_ROOT:=/opt/lean-env/mathlib4}"
: "${LEAN_BIN:=/opt/lean-env/toolchain/bin/lean}"
mkdir -p build/verify/YangMills
out="$PWD/build/verify"
export LEAN_PATH="$out:$MATHLIB_ROOT/.lake/build/lib/lean"
for pkg in "$MATHLIB_ROOT"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
done
"$LEAN_BIN" --version
rev=c1bb5a5566b2bad9d593980d470439f815895317
base="https://raw.githubusercontent.com/yang-mills-group/OpenAI-YM-20261104/$rev/lean/YangMills"
for n in Geometry Wightman WilsonLattice FreeFields CorrelationHierarchy VacuumReconstruction LatticeFields Phases; do
  f="$out/YangMills/$n.lean"
  if [[ ! -f "$f.orig" ]]; then
    curl --retry 2 --max-time 60 -fsSL "$base/$n.lean" -o "$f.part"
    mv "$f.part" "$f.orig"
  fi
done
(cd "$out/YangMills" && sha256sum -c ../../../interfaces.sha256)
for n in Geometry Wightman WilsonLattice FreeFields CorrelationHierarchy VacuumReconstruction LatticeFields Phases; do
  f="$out/YangMills/$n.lean"
  {
    echo module
    if [[ "$n" == Wightman ]]; then echo 'public import Mathlib.Analysis.InnerProductSpace.Adjoint'; fi
    sed -e 's/^import /public import /' -e '/^set_option autoImplicit/i @[expose] public section' "$f.orig"
  } >"$f"
  (cd "$out" && "$LEAN_BIN" -j1 -o "YangMills/$n.olean" "YangMills/$n.lean")
done
for n in Dyadic WilsonTransfer Quarter Mirror Selector Trains; do
  "$LEAN_BIN" -j1 -o "$out/$n.olean" "$n.lean" | tee "$out/$n.txt"
  grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$n.txt"
  if grep -q 'sorryAx' "$out/$n.txt"; then exit 1; fi
done
