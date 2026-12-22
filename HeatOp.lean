import Layers
noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {H : HilbertSpace} {t s : ℝ}

theorem normByForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : V →L[ℂ] V) (f : V → ℝ) (form : ∀ v, inner ℂ v (L v) = (f v:ℂ))
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ v, |f v| ≤ B * ‖v‖^2) : ‖L‖ ≤ B := by
  have eq (v : V) : inner ℂ (L v) v = (f v:ℂ) := by rw [← inner_conj_symm,form,Complex.conj_ofReal]
  have symm : L.toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    change conj (inner ℂ (L v) v) = inner ℂ (L v) v
    rw [eq,Complex.conj_ofReal]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient L symm]
  apply ciSup_le
  intro v
  by_cases e : v = 0
  · simpa [e] using hB
  change |(inner ℂ (L v) v).re / ‖v‖^2| ≤ B
  rw [eq,Complex.ofReal_re,abs_div,abs_sq,div_le_iff₀ (pow_pos (norm_pos_iff.mpr e) _)]
  exact bd v

theorem layerError (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t) (n : ℕ) :
    |(∫ p, stair t n p ∂E.diagonal v) - ∫ p, heat t p ∂E.diagonal v| ≤
      (scaleN n).val * ‖v‖^2 := by
  simpa [massDiag] using stairError (μ := E.diagonal v) (integrable_const (1:ℝ))
    (fun _ => zero_le_one) ht n (by simpa using heatInt (E.diagonal v) ht)

theorem layerCauchy (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) : CauchySeq (layerOp E t) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scaleLimit.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have pos (k : ℕ) : 0 < (scaleN k).val := by simp [scaleN]; positivity
  have hmn : (scaleN m).val + (scaleN n).val < ε := by
    simpa using add_lt_add (hN m hm) (hN n hn)
  refine lt_of_le_of_lt ?_ hmn
  let F (n : ℕ) (v : H.carrier) := ∫ p, stair t n p ∂E.diagonal v
  apply normByForm _ (fun v => F m v - F n v) _ (add_nonneg (pos m).le (pos n).le)
  · intro v
    rw [add_mul]
    exact (abs_sub_le _ (∫ p, heat t p ∂E.diagonal v) _).trans
      (add_le_add (layerError E v ht m) (by rw [abs_sub_comm]; exact layerError E v ht n))
  intro v
  rw [sub_apply,inner_sub_right,layerDiag,layerDiag,Complex.ofReal_sub]

def heatOp (E : EnergyMomentumMeasure H) (t : ℝ) : H.Operator :=
  limUnder atTop (layerOp E t)

theorem heatOpLimit (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) :
    Tendsto (layerOp E t) atTop (𝓝 (heatOp E t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (layerCauchy E ht))

theorem heatPair (E : EnergyMomentumMeasure H) (v w : H.carrier)
    {f : Spacetime → ℝ} (hf : Integrable f (E.diagonal v)) (hp : ∀ p, 0 ≤ f p) (ht : 0 ≤ t)
    (hi : Integrable (fun p => heat t p * f p) (E.diagonal v))
    (pair : ∀ B, MeasurableSet B → inner ℂ v (E.projection B w) =
      ((∫ p in B, f p ∂E.diagonal v : ℝ):ℂ)) :
    inner ℂ v (heatOp E t w) = ((∫ p, heat t p * f p ∂E.diagonal v : ℝ):ℂ) := by
  have hl : Tendsto (fun n => ∫ p, stair t n p * f p ∂E.diagonal v) atTop
      (𝓝 (∫ p, heat t p * f p ∂E.diagonal v)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have h := scaleLimit.mul_const (∫ p, f p ∂E.diagonal v)
    rw [zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (stairError hf hp ht n hi) hn
  have g := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ)
    (((show Continuous (fun L : H.Operator => L w) from continuous_id.clm_apply continuous_const).tendsto _).comp (heatOpLimit E ht))
  exact tendsto_nhds_unique g ((Complex.continuous_ofReal.tendsto _ |>.comp hl).congr'
    (Eventually.of_forall fun n => (layerPair E v w hf t n pair).symm))

theorem heatDiag (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t) :
    inner ℂ v (heatOp E t v) = ((∫ p, heat t p ∂E.diagonal v : ℝ):ℂ) := by
  simpa using heatPair E v v (integrable_const (1:ℝ)) (fun _ => zero_le_one) ht
    (by simpa using heatInt (E.diagonal v) ht) (fun B hb => by rw [← E.diagonalIdentity hb]; simp)

#print axioms heatOpLimit
#print axioms heatDiag
end SpectralTransfer
