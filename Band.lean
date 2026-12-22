import Bridge

noncomputable section
open MeasureTheory YangMills Filter Topology
namespace SpectralTransfer

/-- A bounded version off the forward cone. -/
def heat (t : ℝ) (p : Spacetime) := Real.exp (-t * max (time p) 0)
def weight (h : ℝ) (p : Spacetime) := (1 - heat h p)^2
def kernel (h t : ℝ) (p : Spacetime) := heat t p * weight h p

theorem heatAdd (s t : ℝ) (p : Spacetime) :
    heat (s+t) p = heat s p * heat t p := by
  unfold heat
  rw [← Real.exp_add]
  congr 1
  ring

theorem heatPow (n : ℕ) (t : ℝ) (p : Spacetime) :
    heat (n*t) p = heat t p ^ n := by
  unfold heat
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem heatRange {t : ℝ} (ht : 0 ≤ t) (p : Spacetime) :
    0 ≤ heat t p ∧ heat t p ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _))⟩

theorem continuousHeat (t : ℝ) : Continuous (heat t) := by
  have c : Continuous time := by unfold time; fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (c.max continuous_const))

variable (μ : Measure Spacetime) [IsFiniteMeasure μ]
theorem heatInt {t : ℝ} (ht : 0 ≤ t) : Integrable (heat t) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (continuousHeat t).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (heatRange ht p).1]
  exact (heatRange ht p).2

theorem kernelInt {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : Integrable (kernel h t) μ := by
  have c : Continuous (kernel h t) :=
    (continuousHeat t).mul ((continuous_const.sub (continuousHeat h)).pow 2)
  refine (integrable_const (μ := μ) (1:ℝ)).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  unfold kernel weight
  rw [Real.norm_of_nonneg (mul_nonneg (heatRange ht p).1 (sq_nonneg _))]
  exact mul_le_one₀ (heatRange ht p).2 (sq_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr (heatRange hh p).2) (sub_le_self _ (heatRange hh p).1))

/-- Pointwise domination avoids all exchanges of large-time and phase limits. -/
theorem kernelDom {h t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (n : ℕ) (p : Spacetime) :
    b^n * max (kernel h t p - b * kernel h 0 p) 0 ≤ kernel h (n*t) p := by
  have w : 0 ≤ weight h p := sq_nonneg _
  have z : heat 0 p = 1 := by simp [heat]
  unfold kernel
  rw [z,one_mul,heatPow,← sub_mul]
  by_cases hx : b ≤ heat t p
  · rw [max_eq_left (mul_nonneg (sub_nonneg.mpr hx) w)]
    apply mul_le_mul (pow_le_pow_left₀ hb hx n) _ (mul_nonneg (sub_nonneg.mpr hx) w)
      (pow_nonneg (heatRange ht p).1 _)
    exact mul_le_of_le_one_left w ((sub_le_self _ hb).trans (heatRange ht p).2)
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) w),
        mul_zero]
    exact mul_nonneg (pow_nonneg (heatRange ht p).1 _) w

theorem integralDom {h t b : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (hb : 0 ≤ b) (n : ℕ) :
    b^n * max ((∫ p, kernel h t p ∂μ) - b*(∫ p, kernel h 0 p ∂μ)) 0 ≤
      ∫ p, kernel h (n*t) p ∂μ := by
  have hi := (kernelInt μ hh ht).sub ((kernelInt μ hh le_rfl).const_mul b)
  have im := hi.sup (integrable_const (0:ℝ))
  have le : max ((∫ p, kernel h t p ∂μ) - b*(∫ p, kernel h 0 p ∂μ)) 0 ≤
      ∫ p, max (kernel h t p - b*kernel h 0 p) 0 ∂μ := by
    apply max_le
    · rw [← integral_const_mul,← integral_sub (kernelInt μ hh ht)
        ((kernelInt μ hh le_rfl).const_mul b)]
      exact integral_mono hi im (fun p => le_max_left _ _)
    · exact integral_nonneg fun p => le_max_right _ _
  refine le_trans (mul_le_mul_of_nonneg_left le (pow_nonneg hb n)) ?_
  rw [← integral_const_mul]
  exact integral_mono (im.const_mul _) (kernelInt μ hh (by positivity))
    (fun p => kernelDom ht hb n p)

theorem noBand {h δ : ℝ} (hh : 0 < h)
    (small : ∃ M : ℝ, ∀ n : ℕ, (∫ p, kernel h (n*1) p ∂μ) ≤ Real.exp (-δ)^n * M) :
    ∀ᵐ p ∂μ, ¬ (0 < time p ∧ time p < δ) := by
  obtain ⟨M,hM⟩ := small
  have each (r : ℚ) : ∀ᵐ p ∂μ, Real.exp (-δ) < (r:ℝ) →
      kernel h 1 p - r * kernel h 0 p ≤ 0 := by
    by_cases hr : Real.exp (-δ) < (r:ℝ)
    · let g (p : Spacetime) := max (kernel h 1 p - r * kernel h 0 p) 0
      have hi : Integrable g μ := ((kernelInt μ hh.le zero_le_one).sub
        ((kernelInt μ hh.le le_rfl).const_mul (r:ℝ))).sup (integrable_const (0:ℝ))
      have hp : 0 ≤ g := fun p => le_max_right _ _
      have hz : (∫ p, g p ∂μ) = 0 := by
        apply le_antisymm _ (integral_nonneg hp)
        by_contra! bad
        obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => ∫ p, kernel h (n*1) p ∂μ)
          (Real.exp_pos (-δ)).le ⟨M,fun k => hM _⟩ _ hr _ bad
        apply hk.not_ge
        rw [← integral_const_mul]
        exact integral_mono (hi.const_mul _) (kernelInt μ hh.le (by positivity))
          fun p => kernelDom zero_le_one ((Real.exp_pos _).le.trans hr.le) _ p
      filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp hz] with p e
      exact fun _ => (le_max_left _ _).trans (le_of_eq e)
    · exact Eventually.of_forall fun _ h => False.elim (hr h)
  filter_upwards [ae_all_iff.mpr each] with p hp
  rintro ⟨pos,lt⟩
  have ht : Real.exp (-δ) < heat 1 p := by
    unfold heat
    rw [max_eq_left pos.le,neg_one_mul]
    exact Real.exp_lt_exp.mpr (neg_lt_neg lt)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht
  have hw : 0 < weight h p := by
    apply pow_pos
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    rw [max_eq_left pos.le]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) pos
  have e := hp r hr
  unfold kernel at e
  rw [show heat 0 p = 1 by simp [heat],one_mul,← sub_mul] at e
  exact (mul_pos (sub_pos.mpr hr') hw).not_ge e
#print axioms noBand
end SpectralTransfer
