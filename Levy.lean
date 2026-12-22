import Wick
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800

open scoped Classical in
def unitLaw (μ : Measure Spacetime) [IsFiniteMeasure μ] : ProbabilityMeasure Spacetime :=
  if h : μ Set.univ ≠ 0 then
    ⟨(μ Set.univ)⁻¹ • μ,⟨by
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem massNonzero (μ : Measure Spacetime) [IsFiniteMeasure μ] :
    charFun μ 0 ≠ 0 ↔ μ Set.univ ≠ 0 := by
  rw [charFun_zero,Ne,Complex.ofReal_eq_zero,measureReal_eq_zero_iff]

theorem unitLawChar (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (h : charFun μ 0 ≠ 0) (t : Spacetime) :
    charFun (unitLaw μ) t = charFun μ t / charFun μ 0 := by
  rw [unitLaw,dif_pos ((massNonzero μ).mp h)]
  change charFun ((μ Set.univ)⁻¹ • μ) t = _
  rw [charFun_zero,charFun_apply,charFun_apply]
  simp only [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    Complex.ofReal_inv,measureReal_def,div_eq_mul_inv,mul_comm]

theorem unitLawNull (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (h : charFun μ 0 ≠ 0) {B : Set Spacetime} :
    (unitLaw μ : Measure Spacetime) B = 0 ↔ μ B = 0 := by
  rw [unitLaw,dif_pos ((massNonzero μ).mp h)]
  change ((μ Set.univ)⁻¹ • μ) B = 0 ↔ _
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero]
  simp [measure_ne_top]

/-- For the band argument, convergence of translated scalar pairings is sufficient.
    No convergence of the vectors in the Hilbert space is required. -/
theorem openNull {μ : Measure Spacetime} [IsFiniteMeasure μ]
    {ν : ℕ → Measure Spacetime} [∀ n, IsFiniteMeasure (ν n)] {B : Set Spacetime}
    (ho : IsOpen B) (hn : ∀ n, ν n B = 0)
    (hc : ∀ t, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun μ t))) :
    μ B = 0 := by
  by_cases hz : charFun μ 0 = 0
  · have h : μ Set.univ = 0 := by simpa [charFun_zero,measureReal_eq_zero_iff] using hz
    exact measure_mono_null (Set.subset_univ B) h
  have he : ∀ᶠ n in atTop, charFun (ν n) 0 ≠ 0 := (hc 0).eventually_ne hz
  have hl : Tendsto (fun n => unitLaw (ν n)) atTop (𝓝 (unitLaw μ)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    rw [unitLawChar μ hz]
    apply ((hc t).div (hc 0) hz).congr'
    filter_upwards [he] with n h using (unitLawChar (ν n) h t).symm
  have zero : (fun n => (unitLaw (ν n) : Measure Spacetime) B) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [he] with n h using (unitLawNull (ν n) h).mpr (hn n)
  have bound := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl ho
  rw [liminf_congr zero,liminf_const] at bound
  exact (unitLawNull μ hz).mp (le_bot_iff.mp bound)

variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ} {δ : ℝ}

theorem passBand (h0 : Q.W0) (u : ℕ → H.carrier) (v : H.carrier)
    (hu : ∀ n, Q.energyMomentum.projection (band δ) (u n) = 0)
    (hv : ∀ b, Tendsto (fun n => inner ℂ (u n) (Q.translations.operator b (u n)))
      atTop (𝓝 (inner ℂ v (Q.translations.operator b v)))) :
    Q.energyMomentum.projection (band δ) v = 0 := by
  have ho : IsOpen (band δ) :=
    (isOpen_lt continuous_const timeCont).inter (isOpen_lt timeCont continuous_const)
  apply (nullProjection _ (measurableBand δ) _).mp
  apply openNull (ν := fun n => Q.energyMomentum.diagonal (u n)) ho
    (fun n => (nullProjection _ (measurableBand δ) _).mpr (hu n))
  intro b
  simp only [h0.spectralRepresentation]
  exact hv b
#print axioms passBand
end SpectralTransfer
