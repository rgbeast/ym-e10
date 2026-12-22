import Quotients
import Mathlib.Analysis.InnerProductSpace.Rayleigh
noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 170000
variable {H : HilbertSpace} {t s : ℝ}

def level (t : ℝ) (n i : ℕ) : Set Spacetime :=
  {p | (i:ℝ) < ((n:ℝ)+1) * heat t p}

theorem levelMeas (t : ℝ) (n i : ℕ) : MeasurableSet (level t n i) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuousHeat t))).measurableSet

def stair (t : ℝ) (n : ℕ) (p : Spacetime) : ℝ :=
  (scaleN n).val * ∑ i ∈ Finset.range (n+1), (level t n i).indicator (fun _ => (1:ℝ)) p

theorem stairRange (ht : 0 ≤ t) (n : ℕ) (p : Spacetime) :
    heat t p ≤ stair t n p ∧ stair t n p ≤ heat t p + (scaleN n).val := by
  let x := ((n:ℝ)+1) * heat t p
  have hx : 0 ≤ x := mul_nonneg (by positivity) (heatRange ht p).1
  have hn : ⌈x⌉₊ ≤ n+1 := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_of_le_one_right (by positivity) (heatRange ht p).2)
  have eq : (Finset.range (n+1)).filter (fun i : ℕ => (i:ℝ) < x) = Finset.range ⌈x⌉₊ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,← Nat.lt_ceil]
    exact ⟨And.right,fun h => ⟨h.trans_le hn,h⟩⟩
  have sum : stair t n p = (⌈x⌉₊:ℝ) / (n+1:ℝ) := by
    unfold stair
    simp only [Set.indicator,level,Set.mem_setOf_eq]
    change _ * (∑ i ∈ Finset.range (n+1), if (i:ℝ) < x then (1:ℝ) else 0) = _
    rw [← Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    simp [scaleN,div_eq_mul_inv,mul_comm]
  have hn' : 0 < (n:ℝ)+1 := by positivity
  rw [sum]
  constructor
  · rw [le_div_iff₀ hn',mul_comm]
    exact Nat.le_ceil x
  · change _ ≤ heat t p + 1 / ((n:ℝ)+1)
    rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm]
    exact (Nat.ceil_lt_add_one hx).le

theorem stairIntegral {μ : Measure Spacetime} {f : Spacetime → ℝ}
    (hf : Integrable f μ) (t : ℝ) (n : ℕ) :
    Integrable (fun p => stair t n p * f p) μ ∧
    (∫ p, stair t n p * f p ∂μ) =
      (scaleN n).val * ∑ i ∈ Finset.range (n+1), ∫ p in level t n i, f p ∂μ := by
  have e : (fun p => stair t n p * f p) =
      fun p => (scaleN n).val * ∑ i ∈ Finset.range (n+1), (level t n i).indicator f p := by
    funext p
    rw [stair,mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∈ level t n i <;> simp [h]
  rw [e]
  have hi (i : ℕ) (_ : i ∈ Finset.range (n+1)) := hf.indicator (levelMeas t n i)
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp only [integral_indicator (levelMeas t n _)]

theorem stairError {μ : Measure Spacetime} [IsFiniteMeasure μ] {f : Spacetime → ℝ}
    (hf : Integrable f μ) (hf' : ∀ p, 0 ≤ f p) (ht : 0 ≤ t) (n : ℕ)
    (hi : Integrable (fun p => heat t p * f p) μ) :
    |(∫ p, stair t n p * f p ∂μ) - ∫ p, heat t p * f p ∂μ| ≤
      (scaleN n).val * ∫ p, f p ∂μ := by
  have hs := (stairIntegral hf t n).1
  rw [← integral_sub hs hi,← integral_const_mul]
  have nonneg (p) : 0 ≤ stair t n p * f p - heat t p * f p :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (stairRange ht n p).1 (hf' p))
  rw [abs_of_nonneg (integral_nonneg nonneg)]
  apply integral_mono (hs.sub hi) (hf.const_mul _)
  intro p
  simp only [Pi.sub_apply,← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [(stairRange ht n p).2]) (hf' p)

def layerOp (E : EnergyMomentumMeasure H) (t : ℝ) (n : ℕ) : H.Operator :=
  ((scaleN n).val:ℂ) • ∑ i ∈ Finset.range (n+1), E.projection (level t n i)

theorem layerPair (E : EnergyMomentumMeasure H) (v w : H.carrier) {f : Spacetime → ℝ}
    (hf : Integrable f (E.diagonal v)) (t : ℝ) (n : ℕ)
    (pair : ∀ B, MeasurableSet B → inner ℂ v (E.projection B w) =
      ((∫ p in B, f p ∂E.diagonal v : ℝ):ℂ)) :
    inner ℂ v (layerOp E t n w) = ((∫ p, stair t n p * f p ∂E.diagonal v : ℝ):ℂ) := by
  rw [(stairIntegral hf t n).2]
  simp only [layerOp,smul_apply,sum_apply,
    inner_smul_right,inner_sum,pair _ (levelMeas _ _ _),Complex.ofReal_mul,Complex.ofReal_sum]

theorem layerDiag (E : EnergyMomentumMeasure H) (v : H.carrier) (t : ℝ) (n : ℕ) :
    inner ℂ v (layerOp E t n v) = ((∫ p, stair t n p ∂E.diagonal v : ℝ):ℂ) := by
  simpa using layerPair E v v (integrable_const (1:ℝ)) t n (fun B hb => by
    rw [← E.diagonalIdentity hb]
    simp)

#print axioms layerDiag
end SpectralTransfer
