import WilsonTransfer
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {ι : Type*}

def rateSpace (S : H.Operator) (a : ℝ) : Submodule ℂ H.carrier where
  carrier := {v | ∃ M : ℝ, ∀ n : ℕ, ‖(S^n) v‖^2 ≤ a^n * M}
  zero_mem' := by exact ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨2*(M+N), fun n => ?_⟩
    rw [map_add]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) ?_
    nlinarith [hM n, hN n, sq_nonneg (‖(S^n) x‖ - ‖(S^n) y‖)]
  smul_mem' := by
    rintro z x ⟨M,hM⟩
    refine ⟨‖z‖^2*M, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_pow, ← mul_assoc, mul_comm (a^n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM n) (sq_nonneg _)

theorem sharpRate {S : H.Operator} (hs : IsSelfAdjoint S)
    {a : ℝ} (ha : 0 ≤ a) {v : H.carrier} (hv : v ∈ rateSpace S a) :
    ‖S v‖^2 ≤ a*‖v‖^2 := by
  obtain ⟨M,hM⟩ := hv
  by_cases hz : v = 0
  · simp [hz]
  have hp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hz) _
  by_contra! bad
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ hp).mpr bad)
  obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => ‖(S^n) v‖^2) ha
    ⟨M,fun k => hM _⟩ b hb _ hp
  have aux := amplify (fun n => ‖(S^n) v‖^2) b (ha.trans hb.le)
    (by simpa using hp) (by simpa using ((lt_div_iff₀ hp).mp hb').le)
    (fun n => by simpa using momentCS S hs v n) k
  exact hk.not_ge (by simpa using aux)

/-- Only the individual generators need a prefactor. The Hilbert space
    estimate on the closure has sharp constant one. -/
theorem onComplement {S B : H.Operator} (hs : IsSelfAdjoint S) (hb : IsSelfAdjoint B)
    {a : ℝ} (ha : 0 ≤ a) (W : ι → H.carrier)
    (total : Dense (Submodule.span ℂ (Set.range W) : Set H.carrier))
    (hw : ∀ i, B (W i) ∈ rateSpace S a) (v : H.carrier) (hv : v ∈ B.kerᗮ) :
    ‖S v‖^2 ≤ a*‖v‖^2 := by
  let good : Set H.carrier := {x | ‖S x‖^2 ≤ a*‖x‖^2}
  have closed : IsClosed good := isClosed_le (S.continuous.norm.pow 2)
    (continuous_const.mul (continuous_norm.pow 2))
  have sub : Submodule.span ℂ (Set.range W) ≤
      (rateSpace S a).comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  have allB (u : H.carrier) : B u ∈ good := by
    change u ∈ B ⁻¹' good
    exact closure_minimal (fun x hx => sharpRate hs ha (sub hx))
      (closed.preimage B.continuous) (total u)
  have he : ContinuousLinearMap.adjoint B = B := hb
  rw [ContinuousLinearMap.orthogonal_ker, he] at hv
  apply closure_minimal (s := (B.range : Set H.carrier)) _ closed hv
  rintro _ ⟨u,rfl⟩
  exact allB u
#print axioms onComplement

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem generatorRate (h : T.Reconstructed) (P : Reconstruction.Phases T)
    (S : ∀ x, (P.phaseTheory x).1.Operator)
    (hs : ∀ x, IsSelfAdjoint (S x)) (hc : ∀ x v, ‖S x v‖ ≤ ‖v‖)
    (V : ∀ x, (P.phaseTheory x).1.carrier)
    (F : ℕ → Option T.Character → ℝ)
    (read : ∀ n, Reading T (F n))
    (gram : ∀ n x, F n (some x) = ‖((S x)^n) (V x)‖ ^ 2)
    {a : ℝ} (ha : 0 ≤ a)
    (mixed : ∃ M : ℝ, ∀ n : ℕ, F n none ≤ a^n * M) :
    V T.selected ∈ rateSpace (S T.selected) a := by
  obtain ⟨M,hM⟩ := mixed
  refine ⟨‖V T.selected‖^2, fun n => ?_⟩
  have contract (x) (v : (P.phaseTheory x).1.carrier) (m : ℕ) :
      ‖((S x)^m) v‖ ≤ ‖v‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hc x _).trans ih
  have eq (m : ℕ) (x) : F (n*m) (some x) = ‖(((S x)^n)^m) (V x)‖^2 := by
    rw [gram, pow_mul]
  have step : F (n*1) (some T.selected) ≤ a^n * F (n*0) (some T.selected) := by
    refine wilsonTransfer h (fun m => F (n*m)) (fun m => read _) ?_ ?_ ?_
      (pow_nonneg ha n) (dyadicSmall (f := fun m => F (n*m) none) (pow_nonneg ha n)
        ⟨M,fun k => by rw [← pow_mul]; exact hM _⟩)
    · intro m x
      rw [eq]
      exact sq_nonneg _
    · intro x
      rw [eq,eq,pow_one,pow_zero,one_apply_eq_self]
      exact pow_le_pow_left₀ (norm_nonneg _) (contract x _ n) _
    · intro m x
      rw [eq,eq,eq,pow_zero,one_apply_eq_self]
      exact momentCS _ ((hs x).pow n) _ _
  simpa only [eq, pow_one, pow_zero, one_apply_eq_self] using step
#print axioms generatorRate
end SpectralTransfer
