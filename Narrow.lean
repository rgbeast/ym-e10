import Widths
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

def bell (p : Points n) : ℂ := Complex.exp (-Real.pi * (‖p‖:ℂ)^2)

theorem bellIntegral : (∫ p : Points n, bell p) = 1 := by
  unfold bell
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm
    (show 0 < (Real.pi:ℂ).re from Real.pi_pos),div_self (by exact_mod_cast Real.pi_ne_zero),
    Complex.one_cpow]

theorem bellIntegrable : Integrable (bell (n := n)) := by
  have eq : bell (n := n) = ⇑(gaussianTest Real.pi_pos (0 : Points n) 0 0) := by
    funext p; change _ = Complex.exp (gaussianPhase _ _ _ _ _); simp [bell,gaussianPhase]
  rw [eq]
  exact SchwartzMap.integrable _

theorem weightValue (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ) (p : Points n) :
    weights r y h 0 (dilate r p + y) = ((dilate r).det:ℂ)⁻¹ * bell p := by
  have e (i : Fin n) : site (r i) (y i) (h i) 0 ((dilate r p+y) i) =
      (((r i).val:ℂ)^4)⁻¹ * Complex.exp (-Real.pi * (‖p i‖:ℂ)^2) := by
    change _ * Complex.exp (gaussianPhase (rate (r i)) (y i) (pureTime (h i)) 0 _) = _
    congr 2
    have hr : (r i).val ≠ 0 := (r i).property.ne'
    simp [gaussianPhase,dilate_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (r i).property,rate]
    field_simp [Complex.ofReal_ne_zero.mpr hr]
  have u : (‖p‖:ℂ)^2 = ∑ i, (‖p i‖:ℂ)^2 := by
    simp only [← Complex.ofReal_pow,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
      Complex.ofReal_sum]
  simp only [weights,e,Finset.prod_mul_distrib,Finset.prod_inv_distrib,
    ← Complex.exp_sum,det_dilate,Complex.ofReal_prod,Complex.ofReal_pow,bell,u,Finset.mul_sum]

theorem changeWidths (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ)
    (F : Points n → ℂ) (hc : Continuous F) :
    (∫ p, F p * weights r y h 0 p) = ∫ p, F (dilate r p+y) * bell p := by
  let g := fun p => F (p+y) * weights r y h 0 (p+y)
  have hg : Continuous g := by
    unfold g weights
    apply Continuous.mul (hc.comp (continuous_id.add continuous_const))
    exact continuous_finsetProd _ fun i _ =>
      (site (r i) (y i) (h i) 0).continuous.comp
        ((PiLp.continuous_apply 2 _ i).comp (continuous_id.add continuous_const))
  have he := integral_map (μ := volume)
    (dilate r).continuous_of_finiteDimensional.measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det_pos r).ne',
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (det_pos r)),Complex.real_smul,Complex.ofReal_inv] at he
  rw [← integral_add_right_eq_self _ y]
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (det_pos r).ne'))
  change _ * (∫ p, g p) = _
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [g]
  rw [weightValue]
  ring

theorem siteIntegral (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (r : Fin n → Width) (y : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    A.fields.vacuumExpectation l (fun i => site (r i) (y i) (h i) Complex.I) =
    ∫ p, lineWave S l h Complex.I (dilate r p+y) * bell p := by
  obtain ⟨f,hf,ht⟩ := S.tensor n l (fun i => site (r i) (y i) (h i) Complex.I)
  rw [← ht,fixedTestShift S l hh (widthShift S l r y h hf)]
  exact changeWidths r y h _ (lineCont S l hh (by simp [upper]))

theorem narrow {α : Type} {L : Filter α} [L.IsCountablyGenerated]
    (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (r : α → Fin n → Width) (hr : ∀ i, Tendsto (fun a => (r a i).val) L (𝓝 0))
    (y : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    Tendsto (fun a => A.fields.vacuumExpectation l
      (fun i => site (r a i) (y i) (h i) Complex.I)) L (𝓝 (lineWave S l h Complex.I y)) := by
  let F := lineWave S l h Complex.I
  have hi : Complex.I ∈ upper := by simp [upper]
  have hc := lineCont S l hh hi
  obtain ⟨B,_,hb⟩ := lineBound S l hh hi
  have lim : Tendsto (fun a => ∫ p, F (dilate (r a) p+y)*bell p)
      L (𝓝 (∫ p : Points n, F y * bell p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => B * ‖bell p‖)
    · exact Eventually.of_forall fun a =>
        (hc.comp ((dilate (r a)).continuous_of_finiteDimensional.add continuous_const)).aestronglyMeasurable.mul
          bellIntegrable.aestronglyMeasurable
    · exact Eventually.of_forall fun a => Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb.self_of_nhds _) (norm_nonneg _)
    · exact bellIntegrable.norm.const_mul B
    · filter_upwards with p
      have h0 : Tendsto (fun a => dilate (r a) p) L (𝓝 0) := by
        have e : Tendsto (fun a i => (r a i).val • p i) L (𝓝 (0 : Fin n → Spacetime)) :=
          tendsto_pi_nhds.mpr fun i => by simpa using (hr i).smul_const (p i)
        exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp e
      have hy : Tendsto (fun a => dilate (r a) p+y) L (𝓝 y) := by simpa using h0.add_const y
      exact (hc.continuousAt.tendsto.comp hy).mul_const _
  rw [integral_const_mul,bellIntegral,mul_one] at lim
  exact lim.congr' (Eventually.of_forall fun a => (siteIntegral S l (r a) y hh).symm)
#print axioms narrow
end SpectralTransfer
