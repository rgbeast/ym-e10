import Laplace

noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

/-- Direct use of the original joint PVM, without an abstract OS operator. -/
theorem nullProjection (E : EnergyMomentumMeasure H) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) :
    E.diagonal v B = 0 ↔ E.projection B v = 0 := by
  have eq := E.diagonalIdentity hb v
  have self : inner ℂ (E.projection B v) (E.projection B v) =
      inner ℂ v (E.projection B v) := by
    have e := ContinuousLinearMap.adjoint_inner_left (E.projection B) (E.projection B v) v
    rw [E.selfAdjoint hb, ← ContinuousLinearMap.comp_apply, E.intersection hb hb,
      Set.inter_self] at e
    exact e
  rw [← measureReal_eq_zero_iff, ← inner_self_eq_zero (𝕜 := ℂ) (x := E.projection B v), self, ← eq]
  simp

theorem vacuumAtom (w0 : Q.W0) (v : H.carrier)
    (hv : inner ℂ Q.fields.vacuum.1 v = 0) :
    Q.energyMomentum.diagonal v {0} = 0 := by
  let E := Q.energyMomentum
  let B : Set Spacetime := {0}
  have hb : MeasurableSet B := measurableSet_singleton _
  let u := E.projection B v
  have geom : E.projection Bᶜ u = 0 := by
    unfold u
    rw [← ContinuousLinearMap.comp_apply, E.intersection hb.compl hb,
      Set.compl_inter_self, E.empty]
    rfl
  have ae : ∀ᵐ p ∂E.diagonal u, p = 0 :=
    ae_iff.mpr ((nullProjection E hb.compl u).mpr geom)
  have fix (y : Spacetime) : Q.translations.operator y u = u := by
    have char : charFun (E.diagonal u) y = charFun (E.diagonal u) 0 := by
      rw [charFun_apply,charFun_apply]
      apply integral_congr_ae
      filter_upwards [ae] with p hp
      simp [hp]
    change charFun (Q.energyMomentum.diagonal u) y =
        charFun (Q.energyMomentum.diagonal u) 0 at char
    rw [w0.spectralRepresentation,w0.spectralRepresentation,
      Q.translations.identity,ContinuousLinearMap.id_apply] at char
    have normeq : ‖u - Q.translations.operator y u‖^2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), char, inner_self_eq_norm_sq,
        Q.translations.unitary]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp normeq))).symm
  obtain ⟨z,hz⟩ := w0.uniqueVacuum u fix
  rw [← measureReal_eq_zero_iff]
  have e := E.diagonalIdentity hb v
  change _ = inner ℂ v u at e
  rw [← hz, inner_smul_right, ← inner_conj_symm, hv] at e
  simpa using e

theorem coneSupport (w0 : Q.W0) (v : H.carrier) :
    ∀ᵐ p ∂Q.energyMomentum.diagonal v, p ∈ forwardCone := by
  have c : Continuous time := by unfold time; fun_prop
  have d : Continuous spatial := by unfold spatial; fun_prop
  have hb : MeasurableSet forwardCone := (isClosed_le d.norm c).measurableSet
  apply ae_iff.mpr
  apply (nullProjection Q.energyMomentum hb.compl v).mpr
  rw [w0.positiveEnergy]
  rfl

theorem positiveSupport (w0 : Q.W0) (v : H.carrier)
    (hv : inner ℂ Q.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂Q.energyMomentum.diagonal v, 0 < time p := by
  have ae : ∀ᵐ p ∂Q.energyMomentum.diagonal v, p ≠ 0 :=
    ae_iff.mpr (by simpa using vacuumAtom w0 v hv)
  filter_upwards [coneSupport w0 v,ae] with p hp hn
  change ‖spatial p‖ ≤ time p at hp
  by_contra! h
  have hs := norm_le_zero_iff.mp (hp.trans h)
  have ht : time p = 0 := le_antisymm h ((norm_nonneg _).trans hp)
  apply hn
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ht
  · exact congrArg (fun z : Space => z j) hs
#print axioms positiveSupport

def SelectedPhaseDecayBound (Q : WightmanTheory H Λ) (δ : ℝ) : Prop :=
  ∀ (v : H.carrier), inner ℂ Q.fields.vacuum.1 v = 0 → ∀ t : ℝ, 0 ≤ t →
    0 ≤ (∫ p, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v) ∧
    (∫ p, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v) ≤ Real.exp (-δ*t)*‖v‖^2

theorem bandToDecay (w0 : Q.W0) {δ : ℝ} (gap : Q.energyMomentum.projection (band δ) = 0) :
    SelectedPhaseDecayBound Q δ := by
  intro v hv t ht
  let μ := Q.energyMomentum.diagonal v
  have hb : μ (band δ) = 0 := (nullProjection _ (measurableBand δ) v).mpr (by rw [gap];rfl)
  have ae : ∀ᵐ p ∂μ, p ∉ band δ := ae_iff.mpr (by simpa using hb)
  have hp := positiveSupport w0 v hv
  have total : μ.real Set.univ = ‖v‖^2 := by
    have eq := Q.energyMomentum.diagonalIdentity MeasurableSet.univ v
    rw [Q.energyMomentum.univ,ContinuousLinearMap.id_apply] at eq
    have e := congrArg Complex.re eq
    simpa only [Complex.ofReal_re,show (inner ℂ v v).re = ‖v‖^2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) v] using e
  have same : (∫ p, Real.exp (-t*time p) ∂μ) = ∫ p, heat t p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp] with p pos
    simp [heat,max_eq_left pos.le]
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  rw [same,← total, mul_comm,← smul_eq_mul,← integral_const]
  apply integral_mono_ae (heatInt μ ht) (integrable_const _)
  filter_upwards [hp,ae] with p pos out
  change heat t p ≤ Real.exp (-δ*t)
  apply Real.exp_le_exp.mpr
  have low : δ ≤ time p := le_of_not_gt (fun h => out ⟨pos,h⟩)
  rw [max_eq_left pos.le,neg_mul,neg_mul,mul_comm δ]
  exact neg_le_neg (mul_le_mul_of_nonneg_left low ht)
#print axioms bandToDecay

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

theorem allBands (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) (x : T.Character) :
    (P.phaseTheory x).2.energyMomentum.projection (band δ) = 0 := by
  let Q := (P.phaseTheory x).2
  let J := Q.energyMomentum.projection (band δ)
  have sub : Submodule.span ℂ (Set.range (L.V x)) ≤ J.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L.toWickData hh m i x)
  have closed : IsClosed (J.ker : Set (P.phaseTheory x).1.carrier) := J.isClosed_ker
  have w1 := (P.source x).axioms.w1.domain
  have domain : Q.fields.domain ≤ J.ker := by
    change (P.phaseTheory x).2.fields.domain ≤ J.ker
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact closure_minimal (fun _ hx => sub hx) closed (L.approx x w)
  apply ContinuousLinearMap.ext
  intro v
  exact closure_minimal (fun _ hx => domain hx) closed (w1.denseDomain v)

theorem physicalTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) : SelectedPhaseDecayBound T.theory δ := by
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact bandToDecay (P.source T.selected).axioms.w0 (allBands r L hh m T.selected)
#print axioms physicalTransfer
end SpectralTransfer
