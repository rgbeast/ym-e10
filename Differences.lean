import JointCut
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}
open YangMills.Wilson
variable {R : Maxwell.Reference G} {D : WilsonData R C} {a b τ : ℝ} {U : Set Spacetime}

theorem vacuumPart (S : PhaseSource T x H A) {v : H.carrier} (ht : 0 < τ)
    (fix : heatOp A.energyMomentum τ v = v) :
    v = (inner ℂ A.fields.vacuum.1 v) • A.fields.vacuum.1 := by
  apply sub_eq_zero.mp
  apply heatFixed S.axioms.w0 _ ht
  · rw [map_sub,map_smul,fix,heatVacuum S.axioms ht.le]
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      S.axioms.w1.domain.normalizedVacuum]
  simp

def differencesV (A : WightmanTheory H T.labels) (r : T.Reconstructed)
    (ha : 0 ≤ a) (b : ℝ) (U : Set Spacetime) (τ : ℝ)
    (w : Samples a b U rationalSites (basisTokens r)) :=
  inc A (w.word ha) τ 0

theorem differencesDense (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) :
    (Submodule.span ℂ (Set.range (differencesV A r ha b U τ))).topologicalClosure =
      complementSpace A := by
  apply le_antisymm
  · have sub : Submodule.span ℂ (Set.range (differencesV A r ha b U τ)) ≤ complementSpace A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact centeredInc S (w.ordered ha) ht.le
    exact closure_minimal (fun _ hw => sub hw) (innerSL ℂ A.fields.vacuum.1).isClosed_ker
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv u hu
  have fix : heatOp A.energyMomentum τ u = u := by
    apply sub_eq_zero.mp
    apply sharpTotal S r ad ha hb op hp zero
    intro w
    have e := Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (f := differencesV A r ha b U τ) w)) hu
    have ez : upBy (T := T) 0 = id := by funext a; simp [upBy]
    simp only [differencesV,inc,shiftSharp,zero_add,ez,List.map_id,inner_sub_right] at e
    rw [inner_sub_left,heatSymm _ ht.le,samplesV,heatWalk S (pointsAbove (w.ordered ha)) ht.le]
    exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  change inner ℂ A.fields.vacuum.1 v = 0 at hv
  rw [vacuumPart S ht fix,inner_smul_left,hv,mul_zero]

#print axioms differencesDense
end SpectralTransfer
