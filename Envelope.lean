import Rapid
noncomputable section
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem boundedCoefficients {a : ℕ → ℕ → ℂ}
    (summ : ∀ m, Summable (fun i => ‖a m i‖))
    (bound : ∀ c : ℕ →ᵇ ℂ, ∃ C, ∀ m, ‖∑' i, c i * a m i‖ ≤ C) :
    ∃ C, ∀ m i, ‖a m i‖ ≤ C := by
  have sn (m) (c : ℕ →ᵇ ℂ) : Summable fun i => ‖c i * a m i‖ := by
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((summ m).mul_left ‖c‖)
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (norm_nonneg _)
  let L (m) : (ℕ →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun c => ∑' i, c i * a m i
      map_add' := fun c d => by
        simp only [BoundedContinuousFunction.add_apply,add_mul]
        exact ((sn m c).of_norm.tsum_add (sn m d).of_norm)
      map_smul' := fun b c => by
        simp only [BoundedContinuousFunction.smul_apply,RingHom.id_apply,smul_eq_mul,
          mul_assoc,tsum_mul_left] }
  let U (m) : (ℕ →ᵇ ℂ) →L[ℂ] ℂ := (L m).mkContinuous (∑' i, ‖a m i‖) (by
    intro c
    rw [mul_comm,← tsum_mul_left]
    apply le_trans (norm_tsum_le_tsum_norm (sn m c))
    exact (sn m c).tsum_le_tsum (fun i => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (norm_nonneg _))
      ((summ m).mul_left ‖c‖))
  obtain ⟨C,hC⟩ := banach_steinhaus (g := U) bound
  refine ⟨C,fun m i => ?_⟩
  let f : C(ℕ,ℂ) := ⟨fun j => if j = i then 1 else 0,continuous_of_discreteTopology⟩
  have le (j) : ‖f j‖ ≤ 1 := by simp [f]; split <;> simp
  let c := BoundedContinuousFunction.mkOfBound f 2 (by
    intro j k
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [le j,le k]))
  have eq : U m c = a m i := by
    change ∑' j, (if j = i then (1:ℂ) else 0) * a m j = _
    simp [ite_mul]
  rw [← eq]
  exact ((U m).le_opNorm c).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr le)).trans (hC m))

variable [FiniteDimensional ℝ E]
    [mE : MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def shiftedIntegral (F : E → ℂ) (f : SchwartzMap E ℂ) (y : E) :=
  ∫ x, F x * f (x-y)

theorem shiftBound {F : E → ℂ} (hf : Continuous F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (f : SchwartzMap E ℂ) (y : E) :
    Integrable (fun x => F x * f (x-y)) ∧
    (∫ x, ‖F x * f (x-y)‖) ≤ M * ∫ x, ‖f x‖ := by
  have hp : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hi : Integrable (fun x => ‖f (x-y)‖) := by
    simpa only [sub_eq_add_neg] using f.integrable.norm.comp_add_right (-y)
  have b (x) : ‖F x * f (x-y)‖ ≤ M * ‖f (x-y)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hi' : Integrable (fun x => F x * f (x-y)) :=
    (hi.const_mul M).mono' (by fun_prop) (Eventually.of_forall b)
  refine ⟨hi',?_⟩
  have k := integral_mono hi'.norm (hi.const_mul M) b
  have e : (∫ x, ‖f (x-y)‖) = ∫ x, ‖f x‖ := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x => ‖f x‖) (-y)
  rwa [integral_const_mul,e] at k

theorem shiftEnvelope {F : ℕ → E → ℂ} (cf : ∀ n, Continuous (F n))
    (bf : ∀ n, ∃ M : ℝ, ∀ x, ‖F n x‖ ≤ M)
    (weak : ∀ g : SchwartzMap E ℂ, ∃ C : ℝ, ∀ n, ‖∫ x, F n x * g x‖ ≤ C)
    (f : SchwartzMap E ℂ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, ‖shiftedIntegral (F n) f y‖ ≤ C*(1+‖y‖)^k := by
  by_contra! fail
  choose m y bad using fun i => fail i (((i:ℝ)+1)/(1/2)^i) (by positivity)
  let a (j i : ℕ) := (rapidWeight y i : ℂ) * shiftedIntegral (F j) f (y i)
  have hw (i) : 0 < rapidWeight y i := by unfold rapidWeight; positivity
  have sw : Summable (rapidWeight y) := by simpa using weightSum y 0
  have summ (j) : Summable (fun i => ‖a j i‖) := by
    obtain ⟨M,hM⟩ := bf j
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (sw.mul_right (M * ∫ x, ‖f x‖))
    intro i
    simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (shiftBound (cf j) hM f (y i)).2) (hw i).le
  have bound (c : ℕ →ᵇ ℂ) : ∃ C, ∀ j, ‖∑' i, c i * a j i‖ ≤ C := by
    obtain ⟨g,hg⟩ := rapidSeries y c f
    obtain ⟨C,hC⟩ := weak g
    refine ⟨C,fun j => ?_⟩
    obtain ⟨M,hM⟩ := bf j
    let G (i : ℕ) (x : E) := (c i * (rapidWeight y i:ℂ)) * (F j x * f (x-y i))
    have hi (i) : Integrable (G i) := (shiftBound (cf j) hM f (y i)).1.const_mul _
    have hs : Summable fun i => ∫ x, ‖G i x‖ := by
      have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
        ((sw.mul_left ‖c‖).mul_right (M * ∫ x, ‖f x‖))
      intro i
      simp only [G,norm_mul,integral_const_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le]
      apply mul_le_mul (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (hw i).le) _
        (integral_nonneg (fun _ => by positivity)) (mul_nonneg (norm_nonneg _) (hw i).le)
      simpa only [norm_mul] using (shiftBound (cf j) hM f (y i)).2
    have e : ∑' i, c i * a j i = ∫ x, F j x * g x := by
      trans ∑' i, ∫ x, G i x
      · simp only [G,integral_const_mul,a,shiftedIntegral,mul_assoc]
      rw [integral_tsum_of_summable_integral_norm hi hs]
      apply integral_congr_ae
      filter_upwards with x
      rw [hg,← tsum_mul_left]
      apply tsum_congr
      intro i
      unfold rapidPart G
      rw [smul_eq_mul]; ring
    rw [e]
    exact hC _
  obtain ⟨C,hC⟩ := boundedCoefficients summ bound
  obtain ⟨i,hi⟩ := exists_nat_gt C
  have h := hC (m i) i
  simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le] at h
  have hb := mul_lt_mul_of_pos_left (bad i) (hw i)
  have e : rapidWeight y i * (((i:ℝ)+1)/(1/2)^i*(1+‖y i‖)^i) = (i:ℝ)+1 := by
    unfold rapidWeight
    field_simp
  rw [e] at hb
  linarith
#print axioms shiftEnvelope
end SpectralTransfer
