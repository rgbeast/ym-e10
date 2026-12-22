#!/usr/bin/env bash
# Run on Linux x86_64. All generated files live under build/v432.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-matched}
extras=(Words Bridge Band Laplace Physical Cluster Separation)
case "$mode" in
 base) target=YangMills/Phases
       extras+=(Tail Window Packet Normalized FiniteWindow Raw Orbit Tube Contour Shift Gaussian Smearing Widths Narrow Sharp PointVector Weak Translate Curve Walk Wick Levy Paired Slices Boundary Kernel Lines) ;;
 continuum|matched)
       target=YangMills/Existence
       extras+=(Tail Continuum Window Packet Normalized FiniteWindow Raw Orbit Tube Verified Contour Shift Gaussian Smearing Widths Narrow Sharp PointVector Weak Translate Curve Walk Wick Levy Paired Slices Boundary Kernel Lines Slab Propagation Frequency Damping Suffix Uniform Recut Locality Box Letters Sites Catalogue Basis Rates Forms Packets GridSites Compare TraceVector Quotients Layers HeatOp Semigroup Restricted Optimum Individual Agreement AgreeLine Distinguish Rapid Envelope Offset Surface Exchange SmearSwap SliceFit Modulation RealFit Density JointCut Differences Witness ComplexForm)
       if [[ $mode != continuum ]]; then extras+=(Matched); fi
       if [[ $mode == matched ]]; then target=YangMills/PerturbativeMatching; fi ;;
 *) echo "Usage: bash verify432.sh [base|continuum|matched] [verified-object-directory]" >&2; exit 2 ;;
esac
if ! test -f build/v432/mathlib/.lake/build/lib/lean/Mathlib/Analysis/InnerProductSpace/Adjoint.olean; then
  bash audit/setup.sh
fi
source audit/env.sh
cmp "$base/original/lake-manifest.json" "$base/lake-manifest.json"
cmp "$base/original/lean-toolchain" "$base/lean-toolchain"
(cd "$base/original"; python3 ../../../audit/deps.py >../deps; sha256sum -c ../../../audit/upstream.sha256 >../integrity.txt)
echo "Verified $(wc -l < "$base/integrity.txt") upstream source checksums."
export CHECK_OUT
CHECK_OUT=$(mktemp -d "$base/verification-XXXXXXXX")
echo "Fresh output directory $CHECK_OUT"
if [[ -n ${2:-} ]]; then
  test "$mode" = matched
  root=$PWD
  (cd "$2"; sha256sum -c "$root/audit/binaries.sha256" > "$CHECK_OUT/binary-checks.txt")
  while read -r mod; do
    mkdir -p "$CHECK_OUT/$(dirname "$mod")"
    cp "$2/$mod.olean" "$CHECK_OUT/$mod.olean"
  done <"$base/deps"
  (cd "$CHECK_OUT"; sha256sum -c "$root/audit/binaries.sha256" >binary-checks.txt)
  echo "Reused $(wc -l < "$CHECK_OUT/binary-checks.txt") upstream objects checked by SHA-256."
fi
bash audit/upstream.sh "$target"
bash audit/bundle.sh "${extras[@]}"
