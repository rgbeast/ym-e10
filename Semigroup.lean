import HeatOp
noncomputable section
open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {H : HilbertSpace} {t s : ℝ} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem heatSymm (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) (v w : H.carrier) :
    inner ℂ (heatOp E t v) w = inner ℂ v (heatOp E t w) := by
  have h : (heatOp E t).toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    change conj (inner ℂ (heatOp E t v) v) = inner ℂ (heatOp E t v) v
    rw [← inner_conj_symm (heatOp E t v) v,heatDiag _ _ ht,Complex.conj_ofReal,Complex.conj_ofReal]
  exact h v w

theorem operatorExt {L K : H.Operator}
    (eq : ∀ v, inner ℂ v (L v) = inner ℂ v (K v)) : L = K := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro v
  change inner ℂ (L v) v = inner ℂ (K v) v
  rw [← inner_conj_symm (L v) v,← inner_conj_symm (K v) v,eq]

theorem heatIdentity (E : EnergyMomentumMeasure H) :
    heatOp E 0 = ContinuousLinearMap.id ℂ H.carrier := by
  apply operatorExt (H := H)
  intro v
  rw [heatDiag _ _ le_rfl,ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K]
  simp [heat,massDiag]

theorem heatCut (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t)
    (B : Set Spacetime) (hb : MeasurableSet B) :
    inner ℂ v (E.projection B (heatOp E t v)) =
      ((∫ p in B, heat t p ∂E.diagonal v : ℝ):ℂ) := by
  let f := B.indicator (fun _ => (1:ℝ))
  have pos (p) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have e : (fun p => heat t p * f p) = B.indicator (heat t) := by
    funext p; by_cases hp : p ∈ B <;> simp [hp,f]
  have h := heatPair E v (E.projection B v) ((integrable_const (1:ℝ)).indicator hb) pos ht
    (by rw [e]; exact (heatInt _ ht).indicator hb) (fun D hd => by
      rw [← ContinuousLinearMap.comp_apply,E.intersection hd hb,← E.diagonalIdentity (hd.inter hb),
        integral_indicator hb,integral_const,Measure.real,Measure.real,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,Measure.restrict_apply hb,Set.inter_comm]
      simp)
  rw [e,integral_indicator hb,← heatSymm _ ht] at h
  have ad := ContinuousLinearMap.adjoint_inner_left (E.projection B) (heatOp E t v) v
  rw [E.selfAdjoint hb] at ad
  rw [← ad,← inner_conj_symm,h,Complex.conj_ofReal]

theorem heatSemigroup (E : EnergyMomentumMeasure H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (heatOp E s).comp (heatOp E t) = heatOp E (s+t) := by
  apply operatorExt (H := H)
  intro v
  have ht' := heatInt (E.diagonal v) (add_nonneg hs ht)
  simp only [show heat (s+t) = fun p => heat s p * heat t p from funext (heatAdd s t)] at ht'
  rw [ContinuousLinearMap.comp_apply,heatDiag _ _ (add_nonneg hs ht),
    heatPair E v _ (heatInt _ ht) (fun p => (heatRange ht p).1) hs ht' (heatCut E v ht)]
  simp only [heatAdd]

theorem heatVacuum (ax : Q.Axioms) (ht : 0 ≤ t) :
    heatOp Q.energyMomentum t Q.fields.vacuum.1 = Q.fields.vacuum.1 := by
  let v := Q.fields.vacuum.1
  let E := Q.energyMomentum
  let o : Orbit Q v :=
    { U := Set.univ
      connected := isPreconnected_univ
      contains := fun _ _ => Set.mem_univ _
      V := fun _ => v
      analytic := fun _ _ _ => analyticAt_const
      realTime := fun a => by rw [← Q.translationCompatibility]; exact (ax.w2.vacuumInvariant _).symm }
  have form (s) (hs : 0 ≤ s) : RCLike.re (inner ℂ v (heatOp E s v)) = ‖v‖^2 := by
    rw [heatDiag _ _ hs]
    exact (orbitLaplace ax.w0 o hs).symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have norm : ‖heatOp E t v‖^2 = ‖v‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),heatSymm _ ht,← ContinuousLinearMap.comp_apply,
      heatSemigroup E ht ht,form _ (add_nonneg ht ht)]
  have z : ‖v - heatOp E t v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm,form _ ht]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm

#print axioms heatIdentity
#print axioms heatSemigroup
#print axioms heatVacuum
end SpectralTransfer
