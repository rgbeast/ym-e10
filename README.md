# Mixed-to-vacuum transfer for PC-141 / YM-E10

[Main paper](selection.pdf) · [TeX](selection.tex) · [Official block](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E10/) · [Work log](log.md) · [Verification report in Russian](verification.md) · [Lean 4.32 build](lean432-check.txt) · [Single Lean source](audit/Audit.lean)

The proposed solution addresses the **transfer** in YM-E10 on the November Wilson family. Theorem 1 proves equality of the optimal normalized mixed bound on local time differences with the worst physical bound off the vacuum over all characters. A supplied common exponential rate therefore passes unchanged to the selected vacuum even if that character has probability zero. The paper also proves actual inverse-square decay for the generating differences and phase-centered strict words. An inverse-square estimate with test-dependent constants alone gives no positive mass gap.

This is a research draft for expert review. The positive exponential input, the ground comparison of YM-E8 and the conventional identification of YM-D15 are not established here. A full solution of PC-141 is not claimed.

## Contributor

[Grigory I. Rubtsov](https://orcid.org/0000-0002-6106-2673) · Institute for Nuclear Research of the Russian Academy of Sciences · [@rgbeast](https://github.com/rgbeast) · solver

OpenAI Codex (GPT-6) assisted with the research, drafting, internal reviews and Lean formalization. The [work log](log.md) records the process. The raw session files are private.

## Reading guide

| Question | Location in selection.pdf |
|---|---|
| Which Wilson witness is used? | Sections 1–2, the published November run and its specified refinement |
| Why is the comparison valid even at a character of zero probability? | Section 3, finite products of widely separated clusters |
| Why are all mixed degrees of freedom included? | Section 4, the direct integral and its full invariant space |
| Can one compare arbitrary spectral windows simultaneously? | Sections 5–7, total variation continuity, local representatives and a time intertwiner |
| Which decay is established, and which is transferred? | Section 8, including the case of totality only in the selected phase |
| Which inputs of Fedotkin hold on the witness? | Section 9, checks I–IV independently of the auxiliary pressure estimate |
| How are physical vectors, compact tests and the common power bound obtained? | Appendices A–C |
| How does the formal proof reach the full physical space, and how is density checked separately? | Appendix D |

For a sign test, a positive violation f in one phase is amplified by (1 + e f) raised to an even power. Full support makes the integrated violation positive for some finite power. The November train identity realizes it as a limit of mixed tests, contradicting the assumed mixed sign. This argument removes the need for a singleton character space. It leaves open whether ordinary mixed covariances themselves cluster.

## Additional research on the gap criterion

[Companion paper](phase.pdf) · [TeX](phase.tex)

The following section numbers refer to the companion paper.

This research draft derives the optimal transfer of a mixed time-decay estimate to every phase on a November Wilson refinement. Equation (3) identifies the mixed norm on the closed span of time differences with the supremum of physical norms off the vacuum. The proof uses a countable family of local words, the ordered limits, a Gaussian construction of physical vectors, and positivity and full support of the character law. Section 8 gives an inverse-square bound uniform over phases for each strict word. Section 9 reduces strict positivity to the loss of weight in one interior band of periodic transfer ratios. Section 10 reduces that criterion to the single component T₀₁ using the November local translation charge axiom. If its mixed two-point function has exponential rate D, the common gap lies in [D/2, D]. Equation (10) gives a scalar ratio test. Its strict bound remains unproved.

Theorem 6 also gives half the spin-two edge as a lower bound under that charge hypothesis. Compare [Hollenbeck, Conjecture 3](https://github.com/OpenRSI-Foundation/physics-commons/issues/693). The proof uses a compact time filter and a complex boost. It has not been formalized or independently reviewed. We do not deduce the charge hypothesis from Hollenbeck's Euclidean Ward identity.

The theorem assumes the November continuum construction as supplied. It does not show that the norm in (3) is strictly below one or establish the conventional field identification in D15. It is a proof for expert review. There is no official checker for PC-141. The Lean verification below targets the transfer theorem of the main article. The existence proof of the November construction is an external input.

Section 11 gives the bound G(n+1)/G(n) ≤ ((n+2)/(n+3))⁶ and a sharper comparison for any proposed positive shell threshold. It proves that two-point positivity, covariance and conservation alone allow spectra with different edges to agree at finitely many times. It also derives a test using a sequence of matrices on a fixed time interval. Neither the finite examples nor the bound decide strict positivity for the Wilson family.

Section 12 takes differences over one lattice step before the mesh limit. Theorems 8 and 9 give a conditional expectation formula and bounds uniform over at most p times in a fixed window, even for moving nodes separated by one link. The lower bound for the normalized square is 1/(2p²A²) in the limit, where A is the upper end of the window. The dependence on p is sharp in order for conserved positive two-point measures. An estimate uniform over p on the Wilson trajectory is still missing.

Section 13 bounds the near loss by derivatives of the conditional mean and retains the far prediction error. The Hessian constant is 18β on a spatial slice and 6β on links sharing no plaquette. The latter constant is attained for one link at the identity. Cyclic conditional updates recover both losses at fixed cutoff and give finite stopping bounds. The sign needed uniformly in physical time is unresolved.

Section 14 uses an OS-symmetric representative of the same physical stress token. Before the midpoint the signed loss is exactly a sum of nonnegative squares. A normalized commutator can be tested using three neighboring readings. The required positive bound with nested volume and mesh quantifiers is open. A midpoint trajectory may underestimate the edge.

## Reading and reproduction

The manuscript links the pinned Lean definitions and the source papers at the places where they are used. Compare Fedotkin §§8.2, 10.3 and C.4 for the prior first-difference argument. The countable matrix criterion following (3) clarifies exactly what additional estimate would prove a positive rate.

With pdfLaTeX and the standard AMS, Latin Modern, microtype, geometry and hyperref packages, run the following from this directory.

~~~sh
export TMPDIR="$PWD"
mkdir -p build
pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build selection.tex
pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build selection.tex
cp build/selection.pdf selection.pdf
pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build phase.tex
pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build phase.tex
cp build/phase.pdf phase.pdf
~~~

This verifies document compilation only.


## Verification of Theorem 1 in Lean 4.32.0

Use a new working directory containing the source package. On x86-64 Linux, the scripts use Bash, Python 3, curl, GNU tar, zstd and sha256sum. Allow several GB for Lean and the mathlib cache. Run either command from the project root.

~~~sh
bash verify432.sh continuum
bash verify432.sh matched
~~~

The [first check](lean432-continuum.txt) uses the original 18 modules through YangMills.Existence. The [second check](lean432-check.txt) uses the 330-module dependency graph of YangMills.PerturbativeMatching and checks [Matched.lean](Matched.lean) as well. Both commands allocate a fresh output directory. Setup downloads the pinned release and sources, checks hashes and obtains the necessary mathlib artifacts. See [the verification report](verification.md) for the checks actually performed.

Both checks passed, including a kernel replay of the local proof. The axiom lists of all 120 printed declarations in the full check use only propext, Classical.choice and Quot.sound. The original upstream Lean files compile separately. To share the cost of loading mathlib, [bundle.py](audit/bundle.py) collects our local proofs in a single Audit.lean, moving external imports to the header and giving each file its own section. This tests the resulting proof declarations together. It does not test each local file as an independently importable module. [bundle.sh](audit/bundle.sh) checks the axiom lists and runs the Lean kernel replay on Audit.

| Claim | Formal statement |
|---|---|
| Application to the designated November refinement | [matchedTransfer and matchedWitness](Matched.lean) |
| Common exponential rate with independent prefactors | [continuumSamples](Basis.lean), [allSamples](Rates.lean) |
| Optimal mixed quotient and comparison with the selected operator norm | [continuumOptimum](Optimum.lean) |
| Inverse-square bound on a generating difference | [individualRate](Individual.lean) |
| Separation, totality and density of the differences for the same family | [continuumWitness](Witness.lean) |
| Reality of the full complex quadratic pairing | [quadraticReal](ComplexForm.lean) |

The [second compilation of Audit](audit/recheck.txt) used previously compiled upstream objects after SHA-256 verification. It reproduced the same binary. The additional attempt to recompile every upstream module from scratch stopped after 60 matching files due to disk pressure. A [separate replay](audit/replay-graph.txt) covered all 330 project modules plus Audit, starting with the external Lean and mathlib imports. Lean.Replay excludes partial and unsafe definitions. The log lists the 39 generated partial definitions excluded here, all ending in `._unsafe_rec`. No theorem was excluded.

The proof uses the joint spectral measure of each given theory. It supplies the analytic realization from the original fields, proves the open-band argument of Appendix D and separately verifies totality. The direct integral, simultaneous comparison of arbitrary energy windows and the companion paper as a whole remain outside this formalization.

The earlier [Lean 4.35 build](lean-check.txt) covers six modules against eight adapted interfaces. Its separate script is `bash verify.sh` with `LEAN_BIN` and `MATHLIB_ROOT` set for that version. The older [train argument](Trains.lean) has additional hypotheses. The 4.32 proof of the main theorem takes the spectral route.

## Additional checks and companion results

- Run `python3 -B selection_checks.py` with SymPy 1.14.0 for the [phase selection test](selection_checks.txt). A two-state example illustrates a positive violation at a point of zero probability even with a negative initial average.
- Run `python3 -B quarter_checks.py` to reproduce the [two-level trace and spectral packet diagnostics](quarter_checks.txt). They use exact fractions before decimal display.
- Run `python3 -B moments.py` to reproduce [the rational arithmetic](moments.txt). These examples concern general spectral measures. They cannot decide the gap for Wilson measures.

- Run `python3 -B shell_checks.py` with mpmath 1.3.0 for the [finite shell examples](shell_checks.txt). These are numerical checks of the written argument, with 50 decimal digits of working precision.

- Run `python3 -B layer_checks.py` for [exact rational checks](layer_checks.txt) of the two cuts and projection residuals on a two-state ring, and integer interpolation of the Laguerre sums. The ring is a test of the identities only.

- Run `python3 -B plaquette_checks.py` for [integer quaternion checks](plaquette_checks.txt) of action derivatives on a periodic SU(2) lattice. These fixed configurations are not samples from the Wilson measure.

- Run `python3 -B mirror_checks.py` to reproduce the [finite transfer tests](mirror_checks.txt). These use illustrative rational matrices.

No official verdict, expert confirmation, or priority claim is implied.
