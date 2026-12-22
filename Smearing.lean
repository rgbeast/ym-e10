import Gaussian
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} {n : ℕ}

theorem gaussianReal (a : ℝ) (y v : E) (r : ℝ) (p : E) :
    gaussianPhase a y v r p = -a * (‖p-(y+r • v)‖:ℂ)^2 := by
  rw [← sub_sub, ← Complex.ofReal_pow, norm_sub_sq_real, real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm v]
  simp [gaussianPhase]
  ring_nf; simp

theorem gaussianMajor (ha : 0 < a) (y v p : E) (z : ℂ) :
    (gaussianPhase a y v z p).re ≤
      a*‖z‖^2*‖v‖^2 + (gaussianPhase (a/2) y v 0 p).re := by
  have h : ‖p-y‖ ≤ ‖p-y-z.re • v‖ + ‖z.re • v‖ := by
    simpa using norm_add_le (p-y-z.re • v) (z.re • v)
  have m := pow_le_pow_left₀ (norm_nonneg _) h 2
  have e : ‖p-y‖^2 ≤ 2*‖p-y-z.re • v‖^2 + 2*‖z.re • v‖^2 := by
    nlinarith [sq_nonneg (‖p-y-z.re • v‖-‖z.re • v‖)]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at e
  rw [gaussianRe,gaussianRe,← sub_sub,Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.zero_re,Complex.zero_im,zero_smul,add_zero]
  nlinarith [mul_le_mul_of_nonneg_left e ha.le]

theorem shiftVector (h : Fin n → ℝ) (r : ℝ) : slide h r = r • slide h 1 := by
  ext i j
  by_cases hj : j = timeAxis <;> simp [slide,pureTime,hj]

def gaussianSliding (ha : 0 < a) (h : Fin n → ℝ) (y : Points n) :
    Sliding h (gaussianTest ha y (slide h 1) Complex.I) where
  g z p := Complex.exp (gaussianPhase a y (slide h 1) z p)
  measurable z := (gaussianTest ha y (slide h 1) z).continuous.measurable
  entire p := by unfold gaussianPhase; fun_prop
  localBound z := by
    let v := slide h 1
    let C := Real.exp (a*(‖z‖+1)^2*‖v‖^2)
    let g := gaussianTest (half_pos ha) y v 0
    refine ⟨fun p => C * ‖g p‖,g.integrable.norm.const_mul _,?_⟩
    filter_upwards [continuous_norm.continuousAt
      (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with w hw
    intro p
    change ‖w‖ < ‖z‖ + 1 at hw
    change ‖Complex.exp (gaussianPhase a y v w p)‖ ≤
      Real.exp (a*(‖z‖+1)^2*‖v‖^2) * ‖Complex.exp (gaussianPhase (a/2) y v 0 p)‖
    rw [Complex.norm_exp, Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    exact (gaussianMajor ha y v p w).trans (by gcongr)
  realShift r p := by
    rw [gaussianReal,shiftVector h r,add_sub_add_right_eq_sub]
    simp [gaussianPhase]
  finalShift _ := rfl

theorem gaussianTensor (ha : 0 < a) (y v p : Points n) (z : ℂ) :
    gaussianTest ha y v z p =
      Hierarchy.tensorTest (fun i => gaussianTest ha (y i) (v i) z) p := by
  change Complex.exp (gaussianPhase a y v z p) =
    ∏ i, Complex.exp (gaussianPhase a (y i) (v i) z (p i))
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  have normsq (u : Points n) : (‖u‖:ℂ)^2 = ∑ i, (‖u i‖:ℂ)^2 := by
    simp only [← Complex.ofReal_pow,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
      Complex.ofReal_sum]
  simp only [gaussianPhase,normsq,PiLp.inner_apply,Complex.ofReal_sum,PiLp.sub_apply,
    mul_add,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

theorem gaussianShift (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) (ha : 0 < a) (y : Points n) :
    A.fields.vacuumExpectation l (fun i => gaussianTest ha (y i) (slide h 1 i) Complex.I) =
      ∫ p, lineWave S l h Complex.I p * Complex.exp (-a * (‖p-y‖:ℂ)^2) := by
  obtain ⟨f,hf,ht⟩ := S.tensor n l (fun i => gaussianTest ha (y i) (slide h 1 i) Complex.I)
  have eq : f = gaussianTest ha y (slide h 1) Complex.I := by
    ext p
    exact (hf p).trans (gaussianTensor ha y _ p _).symm
  rw [← ht,eq,fixedTestShift S l hh (gaussianSliding ha h y)]
  apply integral_congr_ae
  filter_upwards with p
  simp [gaussianSliding,gaussianPhase]
#print axioms gaussianShift
end SpectralTransfer
