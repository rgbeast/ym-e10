# Verification of YM-E10 for PC-141

This report covers Theorem 1 of the [main paper](selection.pdf) under the assumptions of the [November construction](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills). [YM-E10](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E10/) asks how to transfer a given decay bound to the selected vacuum phase. **Whether a common positive exponential rate exists remains open.** The proof assumes the underlying construction exists. The field identification in YM-D15 and the comparison in YM-E8 are outside its scope.

## A. Review of the mathematical argument

Two separate internal AI reviews examined [transfer and normalization](review-core.md) and [analytic reconstruction](review-analytic.md). Both reviews are in Russian and predate the latest clarifications. External expert review is pending.

| Question | Finding |
|---|---|
| Does the argument use the same theory throughout? | The indices and hierarchy come from `run.refine p hp`. Statements that use the trace normalization fix the phase at `T.selected`. Section 1 distinguishes this requirement from the comparison with an arbitrary phase. |
| Are the tests used for polynomial amplification admissible? | Section 3 expands the powers and factors into finite sums with separated insertions. For each fixed degree, sufficiently large shifts suffice. This argument uses auxiliary hypotheses in `Trains.lean`. The main Lean proof uses positive spectral measures to bypass that step. |
| What if the selected point has measure zero? | A strict violation yields a continuous function whose positive part is strictly positive on an open neighborhood. Full support makes its integral positive. No step divides by the measure of a singleton. |
| Which words separate the phases, and where does the bound hold? | The original words W separate the phases. The differences F have mean zero in every phase. Section 8 specifies the projection onto the orthogonal complement of the vacuum. The ordinary mixed covariance may retain the variance of the phase means. |
| What follows from decay on individual tests? | The (1+t)⁻² bound uses the original word for normalization. Its constant need not control the supremum over normalized differences. The exponential part of the theorem assumes a common rate for all tests and allows a different prefactor for each test. |

The main paper also clarifies how inner products are preserved on completion, which transformation group is used, and the scope of the claims about effective computation. Appendix D gives a proof using an open spectral band.

## B. Correspondence between the Lean statements and the paper

The names below belong to the `SpectralTransfer` namespace. [Basis.lean](Basis.lean) chooses one representative token for each basis vector of each finite-dimensional graded component. The choice may be nonconstructive. The spatial window is the intersection of an open set U with the time-zero hyperplane, with a specified interior point in that hyperplane. Times lie in (a,b), where 0 ≤ a < b. Rational insertion sites with strictly increasing times suffice for any open box in the paper.

| Claim | Formalization |
|---|---|
| Each generator has its own prefactor in a bound valid for all t ≥ 0. | [MixedDecayBound](Bridge.lean) and [difference](Words.lean). The argument `none` selects the mixed table. |
| The physical bound holds for every v with ⟨Ω,v⟩ = 0 and every t ≥ 0. | [SelectedPhaseDecayBound](Physical.lean) and [continuumSamples](Basis.lean). The integral uses the diagonal measure of the given joint spectral resolution. |
| The set of quotients with positive denominator is nonempty. | [traceNonzero](TraceVector.lean) and [ratiosExist](Quotients.lean) use `c.trace` for the designated phase. |
| The two suprema agree and bound the selected phase, including at t = 0. | [continuumOptimum](Optimum.lean) and [restrictedHeat](Restricted.lean). [HeatOp.lean](HeatOp.lean) and [Semigroup.lean](Semigroup.lean) construct the semigroup from spectral projections. |
| A single time difference of a strictly ordered positive-time word satisfies an unconditional bound. | [individualRate](Individual.lean) bounds (1+t)² times the pairing by (1+2h)² times the unshifted diagonal pairing of the original word, both in the mixture and in each phase. |
| One countable family separates all characters. | [catalogueSeparates](Distinguish.lean) uses `c.phaseCorrelations`, continuation from the window, and a limit for distinct sites at coincident times. |
| Reflection, adjoints, centering and integrability are justified. | [crossNodup](Words.lean), [crossGram](Forms.lean), [centeredPacket](Packets.lean) and [phaseToTable](Compare.lean). Continuity on the compact character space ensures integrability of the finite sums. |

The main proof relates Gaussian tests to vectors in the given Hilbert space through [sharpGram](PointVector.lean), [wickIdentity](Wick.lean) and [fromWick](Kernel.lean). In [sharpLaplace and phaseBand](Laplace.lean), spectral positivity and full support rule out spectral mass in the band 0 < E < δ in each phase. The spectral cone and uniqueness of the vacuum handle zero energy separately.

Continuation from the window uses finite differences under spatial translations. [passBand](Levy.lean) and [bandWords](Kernel.lean) extend the absence of mass in the open band to the cyclic vectors of W1. Continuity of the spectral projection extends the conclusion to the whole space. This argument establishes the transfer independently of the density proof for point words.

### Separate verification of density

[continuumWitness](Witness.lean) derives four conclusions from the same `ContinuumLimit` without any additional density assumption.

1. The original catalogue separates characters.
2. Its vectors span a dense subspace.
3. The closed linear span of their time differences equals Ω⊥.
4. The common decay rate transfers to the selected phase.

[heatWalk](JointCut.lean) identifies the time shift with the physical semigroup.

The density proof uses the uniform polynomial bound on translated tests in [shiftEnvelope](Envelope.lean), the interchange of integrals in [boundarySwap](Exchange.lean), Gaussian approximation in [gaussApprox](SmearSwap.lean), [fitAverage](SliceFit.lean) and [fitLimit](RealFit.lean), and vacuum cyclicity in [sharpTotal](Density.lean). [differencesDense](Differences.lean) uses self-adjointness and the characterization of the fixed vectors.

[quadraticReal](ComplexForm.lean) shows that the full complex pairing has zero imaginary part in every phase and in the mixture. Taking the real part in `quadratic` therefore preserves the value of the quotient in the theorem.

## C. Build verification and kernel replay

The checks used Lean 4.32.0 for Linux x86-64, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. The Yang–Mills project was pinned to [revision c1bb5a5](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean) and mathlib to `81a5d257c8e410db227a6665ed08f64fea08e997`. The files `lean-toolchain` and `lake-manifest.json` matched the upstream originals. Checksums for [11 archives](audit/downloads.sha256) and [330 source files](audit/upstream.sha256) matched the recorded versions. The builds used the official Lean binaries and the mathlib cache.

### Continuum and matching interfaces

For `ContinuumLimit`, `bash verify432.sh continuum` compiled 18 upstream modules separately in an empty output directory. It then checked 86 local files as one compilation unit. The [log](lean432-continuum.txt) records 114 calls to `#print axioms` and a successful run of `leanchecker -v Audit`. The [verified source](audit/ContinuumAudit.lean) has SHA-256 `153f2e5e3b74e957e6ca8e863f092c130ff92f739e74e2055b9a03980a6abac2`.

For `MatchedRun`, the build added 312 dependencies to the first 18 modules, compiling each from unchanged upstream sources. The [dependency log](audit/graph.log) records 26 warnings about style, unused parameters and deprecated names in upstream files. The 18 binary modules common to both builds matched byte for byte. Only the dependency graph’s `.olean` files were brought into the separate verification directory.

The [full build](lean432-check.txt) checked all 87 local files together in [Audit.lean](audit/Audit.lean), SHA-256 `fae039348e28dbfe759c969f9081c4b25a8084b29071177b415c3c5ca11a61a9`. **All 120 calls to `#print axioms` returned exactly `[propext, Classical.choice, Quot.sound]`.** The local code produced no `sorryAx` dependencies, additional axioms, warnings or errors. The log includes the types of the key theorems. The compiler and `leanchecker -v Audit` both exited with code 0.

This replay uses the standard Lean kernel with its imported environment. Independent expert review, verification by a different kernel and replay of all of mathlib are outside the scope of this check.

All six statements in [Matched.lean](Matched.lean) use the same `(m.refinement p hp).continuum`. Here p is any strictly increasing sequence of period indices, and m is a supplied witness of `MatchedRun run`.

| Name | Conclusion |
|---|---|
| `matchedTransfer` | A common rate with test-dependent prefactors transfers to the entire orthogonal complement of the vacuum in the selected theory. |
| `matchedWitness` | One statement combines separation of characters, totality of the original vectors, density of the centered differences in the vacuum complement, and transfer. |
| `matchedRate` | An individual difference satisfies an unconditional bound of order (1+t)⁻². |
| `matchedOptimum` | The two suprema agree and bound the selected phase for any phase representation P. The field `vacuumSectors` supplies existence of P. |
| `matchedTail` | For a nonnegative rate, it suffices that the estimate hold for all sufficiently large times, with a separate threshold for each test. |
| `matchedDelay` | For a nonnegative rate, it suffices that the corresponding normalized inequality hold at one fixed positive delay for every finite complex linear combination. |

### Replay of the full dependency graph

All 330 upstream modules were built from scratch once. Slow library reads led us to stop a second clean build after 60 modules. [All 60 outputs](audit/rebuilt.txt) matched the first full build byte for byte. The script then [rebuilt the local proof](audit/recheck.txt) in a new directory using copies of the 330 upstream objects verified by [SHA-256](audit/binaries.sha256). The resulting `Audit.olean` was byte-identical to the first. A second uninterrupted compilation of all 330 upstream files remains unverified.

The supplementary [graph checker](audit/ReplayGraph.lean) started from external Lean and mathlib imports and invoked `Lean.Replay` in dependency order for the 330 project modules, followed by `Audit`. It checked these modules for direct references to `sorryAx` and for new axiom declarations. It found neither.

The [log](audit/replay-graph.txt) covers 10,307 declaration entries. Lean 4.32 excludes unsafe and partial definitions from kernel replay. All 39 exclusions here were generated partial definitions ending in `._unsafe_rec`. Four belong to `Audit` and correspond to `boost`, `jump`, `packet` and `leftAct`. None of the 120 theorems and definitions checked with `#print axioms` was excluded. The log lists every exclusion. The checker confirmed that the remaining 10,268 entries were present in the kernel environment after replay. Lean and mathlib remain trusted dependencies.

### Reproducing the checks

On Linux x86-64, unpack the package into a fresh directory and run either command from the project root. The first checks all statements through `MatchedRun`. The second runs the shorter `ContinuumLimit` check.

```bash
bash verify432.sh matched
bash verify432.sh continuum
```

You will need Bash, Python 3, curl, GNU tar, zstd, sha256sum, access to GitHub and the mathlib cache, and disk space for the tools and libraries. Each run creates an empty output directory. If you already have a prepared project tree, you can check [Audit.lean](audit/Audit.lean) directly as a single file with the original imports. Compile the two versions of Audit separately because they share declarations.

The [bundling script](audit/bundle.py) combines only our local files, replacing module headers with shared imports and a separate section for each file. This checks the proofs together. We did not test each of the 87 local fragments as an independent module with its own imports. The upstream modules were compiled separately. A trial that combined upstream modules encountered a syntax conflict and was excluded from the results. The earlier [Lean 4.35 log](lean-check.txt) covers a version with adapted headers.

On the 4 GB machine used for verification, we applied the Linux `MADV_RANDOM` hint to mapped data files. The [helper](audit/io.c) adjusts file readahead. The default command leaves this option off. A [separate replay without LD_PRELOAD](audit/replay.txt) using the stock leanchecker exited with code 0. To reproduce the memory setting after preparing the tools, run the following commands.

```bash
mkdir -p build/v432
export TMPDIR="$PWD/build/v432"
cc -shared -fPIC -O2 audit/io.c -ldl -o build/v432/io.so
LD_PRELOAD="$PWD/build/v432/io.so" bash verify432.sh matched
```

If you already have a directory containing all 330 compiled modules, pass its path as the second argument to the script, immediately after `matched`. The script verifies the checksums and rebuilds the proof. To replay the graph after a successful full build, set `CHECK_OUT` to the path printed on the `Fresh output directory` line. Run these commands from the project root.

```bash
export CHECK_OUT="/path/to/completed/output"
source audit/env.sh
lean -j1 --run audit/ReplayGraph.lean "$base/deps"
```

Seven separate Python scripts reproduced the saved outputs byte for byte. These checks cover computational examples only. The formalization covers Theorem 1 and the auxiliary results listed above. The claims about the full direct integral, simultaneous comparison of arbitrary spectral windows and the other results in the companion paper require separate verification.
