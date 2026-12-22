base="$PWD/build/v432"
out="${CHECK_OUT:-$base/check}"
export PATH="$base/lean/bin:$PATH" TMPDIR="$base" TEMP="$base" TMP="$base" LEAN_NUM_THREADS=2
export MATHLIB_CACHE_DIR="$base/cache" LEAN_PATH="$out" LEAN_SRC_PATH=""
for d in "$base"/mathlib "$base"/mathlib/.lake/packages/*; do
 export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean" LEAN_SRC_PATH="${LEAN_SRC_PATH:+$LEAN_SRC_PATH:}$d"
done
names=(Geometry Wightman WilsonLattice FreeFields CorrelationHierarchy VacuumReconstruction LatticeFields Phases)
