import Frequency
noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 330000
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem coneNorm {p : Spacetime} (hp : p ∈ forwardCone) : ‖p‖ ≤ 2*time p := by
  change ‖spatial p‖ ≤ time p at hp
  have he : ‖p‖^2 = ‖spatial p‖^2 + time p ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    rw [Fin.sum_univ_castSucc]
    simp [spatial,time]; rfl
  nlinarith [norm_nonneg (spatial p),pow_le_pow_left₀ (norm_nonneg _) hp 2,
    norm_nonneg p]

theorem phaseStep (b : Spacetime) (d : ℝ) {p : Spacetime} (hp : p ∈ forwardCone) :
    ‖phaseFactor b d p - 1‖ ≤ 4*|d| *‖b‖*time p := by
  let z := (inner ℝ p (d • b) : ℂ)*Complex.I
  have hn : ‖phaseFactor b d p - 1‖ ≤ 2*‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact Complex.norm_exp_sub_one_le h
    exact (norm_sub_le _ _).trans (by rw [phaseNorm,norm_one]; linarith)
  have m := norm_inner_le_norm p (d • b) (𝕜 := ℝ)
  dsimp only [z] at hn
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real] at hn
  rw [norm_smul,Real.norm_eq_abs d] at m
  have k := mul_le_mul_of_nonneg_right (coneNorm hp) (mul_nonneg (abs_nonneg d) (norm_nonneg b))
  exact hn.trans (by nlinarith only [m,k])

def radiusFor (b : Spacetime) (c : ℝ) := c / (1024*(‖b‖+1))
theorem radiusPos (b : Spacetime) {c : ℝ} (hc : 0 < c) : 0 < radiusFor b c := by
  unfold radiusFor; positivity

theorem freqDamp (b : Spacetime) {c : ℝ} (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : m*|d| ≤ radiusFor b c)
    {p : Spacetime} (hp : p ∈ forwardCone) :
    ‖freq b d m p‖^2 ≤ ((1/128:ℝ)^m)^2 * Real.exp (c*time p) := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have tp : 0 ≤ time p := (norm_nonneg _).trans (show ‖spatial p‖ ≤ time p from hp)
  have aux : 4*|d| *‖b‖ ≤ (1/128:ℝ)*(c/(2*m)) := by
    unfold radiusFor at hd
    rw [le_div_iff₀ (by positivity)] at hd
    field_simp
    nlinarith only [hd,mul_nonneg pm.le (abs_nonneg d)]
  have e := (phaseStep b d hp).trans (mul_le_mul_of_nonneg_right aux tp)
  let u := c/(2*m)*time p
  have est : ‖phaseFactor b d p-1‖ ≤ (1/128:ℝ)*Real.exp u := by
    rw [mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by norm_num))
  rw [freq,norm_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) est m) 2).trans
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  have h : (↑(2:ℕ):ℝ)*((m:ℝ)*u) = c*time p := by unfold u; push_cast; field_simp
  rw [h]

theorem expSlabInt (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) (c : ℝ) :
    Integrable (fun p => Real.exp (c*time p)) (μ.restrict (slab n)) := by
  refine (integrable_const (μ := μ.restrict (slab n)) (Real.exp (|c| * n))).mono'
    (Real.continuous_exp.comp (continuous_const.mul timeCont)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) (slabMeas n)] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem planeBound (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    {c : ℝ} (hc : 0 < c) (ho : (c:ℂ) ∈ o.U) (b : Spacetime)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : m*|d| ≤ radiusFor b c) (x : ℝ) :
    ‖jump d (plane Q v b) m x‖ ≤ (1/128:ℝ)^m * Real.sqrt (‖v‖*‖o.V c‖) := by
  let μ := Q.energyMomentum.diagonal v
  let k := (1/128:ℝ)^m
  have hi : Integrable (fun p => ‖freq b d m p‖^2) μ := by
    apply (integrable_const (μ := μ) (((2:ℝ)^m)^2)).mono'
    · apply Continuous.aestronglyMeasurable
      unfold freq phaseFactor
      fun_prop
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (freqNorm _ _ _ _) _
  have hl := tendsto_setIntegral_of_monotone slabMeas slabMono
    (hi.integrableOn (s := ⋃ n, slab n))
  rw [slabAll,setIntegral_univ] at hl
  have hr := (Complex.continuous_re.tendsto _).comp
    ((slabLimit Q.energyMomentum v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := o.V c)))
  have e : (∫ p, ‖freq b d m p‖^2 ∂μ) ≤ k^2*(inner ℂ v (o.V c)).re := by
    apply le_of_tendsto_of_tendsto' hl (hr.const_mul (k^2))
    intro n
    dsimp only [Function.comp_apply]
    rw [orbitCutMember w0 o n ho,← integral_const_mul]
    apply integral_mono_ae hi.integrableOn ((expSlabInt _ n _).const_mul _)
    filter_upwards [ae_restrict_of_ae (s := slab n) (coneSupport w0 v)] with p hp
    exact freqDamp b hc hm hd hp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [jumpNorm w0,mul_pow,Real.sq_sqrt (by positivity)]
  exact e.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (norm_inner_le_norm _ _)) (sq_nonneg _))
#print axioms planeBound
end SpectralTransfer
