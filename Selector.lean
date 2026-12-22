module
public import WilsonTransfer

/- Selection by explicit polynomial weights. No measure of an individual
   character occurs in the proof. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology YangMills

namespace SpectralTransfer

theorem gateLower {z e : ℝ} (he : 0 < e) (hz : -1 ≤ e*z) (n : ℕ) :
    z + (n : ℝ) * (e * (max z 0)^2) ≤ (1+e*z)^(2*n)*z := by
  by_cases h : z ≤ 0
  · have hw : (1+e*z)^(2*n) ≤ (1:ℝ) :=
      pow_le_one₀ (by linarith) (by linarith [mul_nonpos_of_nonneg_of_nonpos he.le h])
    rw [max_eq_right h]
    simpa using mul_le_mul_of_nonpos_right hw h
  · have hp : 0 ≤ z := le_of_not_ge h
    rw [max_eq_left hp]
    have hx : 0 ≤ e*z := mul_nonneg he.le hp
    have hpow : 1+(n:ℝ)*(e*z) ≤ (1+e*z)^(2*n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, Nat.mul_succ, pow_add]
        have hb : 1+e*z ≤ (1+e*z)^2 := by nlinarith [sq_nonneg (e*z)]
        have hprod := mul_le_mul ih hb (by linarith) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (e*z))]
    calc
      _ = (1 + (n:ℝ)*(e*z))*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem gateWitness (f : X → ℝ) (hf : Continuous f) (x : X) (hx : 0 < f x) :
    ∃ e : ℝ, 0 < e ∧ ∃ n : ℕ, 0 < ∫ y, (1+e*f y)^(2*n)*f y ∂μ := by
  obtain ⟨b,hb⟩ := (isCompact_range hf).bddBelow
  let e := (1+|b|)⁻¹
  have he : 0 < e := by unfold e; positivity
  have he' (y : X) : -1 ≤ e*f y := by
    unfold e
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1+|b|)]
    have h : b ≤ f y := hb (Set.mem_range_self y)
    linarith [neg_le_abs b]
  let g : X → ℝ := fun y => e * (max (f y) 0)^2
  have gc : Continuous g := continuous_const.mul ((hf.max continuous_const).pow 2)
  have gi : Integrable g μ := gc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have gp : 0 ≤ g := fun y => mul_nonneg he.le (sq_nonneg _)
  have gx : 0 < g x := by
    unfold g
    rw [max_eq_left hx.le]
    positivity
  have hi : 0 < ∫ y, g y ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero gc gi gp gx.ne'
  obtain ⟨n,hn⟩ := exists_nat_gt ((-(∫ y, f y ∂μ))/(∫ y, g y ∂μ))
  refine ⟨e,he,n,?_⟩
  have fi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have wc : Continuous (fun y => (1+e*f y)^(2*n)*f y) :=
    ((continuous_const.add (continuous_const.mul hf)).pow _).mul hf
  have pos : 0 < ∫ y, (f y + (n:ℝ)*g y) ∂μ := by
    rw [integral_add fi (gi.const_mul _), integral_const_mul]
    linarith [(div_lt_iff₀ hi).mp hn]
  exact pos.trans_le (integral_mono (fi.add (gi.const_mul _))
    (wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => gateLower he (he' y) n))

theorem selectWilson {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    (h : T.Reconstructed) (f : Option T.Character → ℝ) (read : Reading T f)
    (mixed : ∀ e : ℝ, 0 < e → ∀ n : ℕ,
      (∫ y, (1+e*f (some y))^(2*n)*f (some y) ∂T.phaseMeasure) ≤ 0) :
    ∀ x, f (some x) ≤ 0 := by
  let _ := h.fullSupport
  let _ := h.normalized
  intro x
  by_contra! hx
  obtain ⟨e,he,n,hn⟩ := gateWitness T.phaseMeasure (fun y => f (some y))
    (resolve h read).1 x hx
  exact (mixed e he n).not_gt hn

#print axioms gateWitness
#print axioms selectWilson
end SpectralTransfer
