import TraceVector
noncomputable section
open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t B : ℝ}
    {U : Set Spacetime} {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {P : Phases T} {ι : Type} {A : ι → PositiveWord C}

def mixedRatios (T : Hierarchy C) (D : WilsonData R C) {ι : Type}
    (A : ι → PositiveWord C) (h t : ℝ) : Set ℝ :=
  {z | ∃ (J : Type) (_ : Fintype J) (u : J → ι) (c : J → ℂ),
    0 < quadratic T D (A ∘ u) c h 0 none ∧ z =
      quadratic T D (A ∘ u) c h t none / quadratic T D (A ∘ u) c h 0 none}

theorem ratioUpper (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (A i)) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    B ∈ upperBounds (mixedRatios T D A h t) ↔ TableBound T D A h t B := by
  constructor
  · intro bound J inst u c
    by_cases pos : 0 < quadratic T D (A ∘ u) c h 0 none
    · exact (div_le_iff₀ pos).mp (bound ⟨J,inst,u,c,pos,rfl⟩)
    have ez := le_antisymm (le_of_not_gt pos)
      (tableNonneg r P ad (v := A ∘ u) (fun i => hv (u i)) c hh le_rfl)
    have he := tableContract r P ad hv hh ht J u c
    rw [ez,mul_zero] at he ⊢
    exact he
  · rintro bound _ ⟨J,inst,u,c,pos,rfl⟩
    exact (div_le_iff₀ pos).mpr (bound J u c)

theorem energyPositive (w0 : Q.W0) {v : H.carrier} (hv : v ≠ 0) (ht : 0 ≤ t) :
    0 < energyForm Q v t := by
  have hn : NeZero (Q.energyMomentum.diagonal v) := by
    constructor
    intro e
    have k := massDiag Q.energyMomentum v
    rw [e] at k
    simp at k
    exact (pow_pos (norm_pos_iff.mpr hv) 2).ne k
  rw [energyHeat w0]
  exact integral_exp_pos (f := fun p => -t * max (time p) 0) (heatInt _ ht)

theorem selectedBound (bd : EveryBound P t B) : PhaseBound T.theory t B := by
  let prop (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) := PhaseBound Z.2 t B
  change prop ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact bd T.selected

theorem compareUpper (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 < t)
    (bound : B ∈ upperBounds (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t))
    (hB : 0 ≤ B) : EveryBound P t B := by
  have bd := (ratioUpper r P ad (fun u => u.ordered ha) hh.le ht.le).mp bound
  intro x v hv
  apply le_of_forall_pos_le_add
  intro ε he
  by_cases vn : v = 0
  · simpa [vn] using (energyContract (P.source x).axioms.w0 v ht.le).trans
      (show ‖v‖^2 ≤ B*‖v‖^2+ε by simp [vn,he.le])
  have hn : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr vn) _
  let B' := B + ε / ‖v‖^2
  have lb : B < B' := lt_add_of_pos_right _ (div_pos he hn)
  have larger : TableBound T D (catalogue ha b U rationalSites (basisTokens r)) h t B' := by
    intro J inst u c
    apply (bd J u c).trans
    refine mul_le_mul_of_nonneg_right lb.le ?_
    exact tableNonneg r P ad (fun i => (u i).ordered ha) c hh.le le_rfl
  have result := tableToPhase r P ad ha hb op hp zero hh ht (hB.trans_lt lb) larger x v hv
  rwa [show B' * ‖v‖^2 = B*‖v‖^2+ε by unfold B'; rw [add_mul,div_mul_cancel₀ _ hn.ne']] at result

theorem ratiosExist (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T) (tr : T.TraceTest)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (t : ℝ) :
    (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t).Nonempty := by
  by_contra fail
  have empty : (0:ℝ) ∈ upperBounds
      (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h 1) := by
    rintro _ ⟨J,inst,u,c,pos,rfl⟩
    exact (fail ⟨_,J,inst,u,c,pos,rfl⟩).elim
  have all := compareUpper r P ad ha hb op hp zero hh zero_lt_one empty le_rfl
  obtain ⟨v,hv,vn⟩ := traceNonzero P tr
  have bad := selectedBound all v hv
  rw [zero_mul] at bad
  exact (energyPositive (selectedSource P).axioms.w0 vn zero_le_one).not_ge bad
#print axioms ratiosExist
end SpectralTransfer
