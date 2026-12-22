import Density
noncomputable section
open MeasureTheory YangMills Filter Topology ProbabilityTheory
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {s t : ℝ} {B : Set Spacetime}

theorem orbitWindow (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    (hb : MeasurableSet B) (ht : 0 ≤ t) :
    inner ℂ v (Q.energyMomentum.projection B (o.V (-t:ℝ))) =
      ((∫ p in B, heat t p ∂Q.energyMomentum.diagonal v : ℝ):ℂ) := by
  let E := Q.energyMomentum
  let μ := (E.diagonal v).restrict B
  have cut (n : ℕ) : inner ℂ (E.projection (slab n) (E.projection B v)) (o.V (-t:ℝ)) =
      ((∫ p in slab n, Real.exp (-t*time p) ∂μ : ℝ):ℂ) := by
    have key := imaginaryAxis _ (complexMGF time (μ.restrict (slab n))) o.connected
      (by simpa using o.contains 0 le_rfl)
      (o.analytic (E.projection (slab n) (E.projection B v)))
      (fun z _ => slabMGF μ n z) (by
        intro a
        rw [o.realTime,← ContinuousLinearMap.comp_apply,E.intersection (slabMeas n) hb]
        unfold E μ
        rw [projectedChar w0 ((slabMeas n).inter hb),charFun_apply,
          Measure.restrict_restrict (slabMeas n)]
        unfold complexMGF
        apply integral_congr_ae
        filter_upwards with p
        simp [pureTime,EuclideanSpace.inner_single_right,time]
        ring_nf)
    have e := key (o.contains t ht)
    rw [complexMGF_ofReal] at e
    exact e
  have eq : (fun p => heat t p) =ᵐ[μ] fun p => Real.exp (-t*time p) := by
    filter_upwards [ae_restrict_of_ae (s := B) (coneSupport w0 v)] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  have rhs := tendsto_setIntegral_of_monotone slabMeas slabMono
    (((heatInt μ ht).congr eq).integrableOn (s := ⋃ n,slab n))
  rw [slabAll,setIntegral_univ,← integral_congr_ae eq] at rhs
  have lim := (slabLimit E (E.projection B v)).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := o.V (-t:ℝ)))
  rw [← ContinuousLinearMap.adjoint_inner_left,Q.energyMomentum.selfAdjoint hb]
  exact tendsto_nhds_unique (lim.congr' (Eventually.of_forall cut))
    ((Complex.continuous_ofReal.tendsto _).comp rhs)

theorem heatWalk {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {A : WightmanTheory H T.labels} (S : Reconstruction.PhaseSource T x H A)
    {w : List (Letter T)} (hw : above w) (ht : 0 ≤ t) :
    heatOp A.energyMomentum t (sharp A w) = sharp A (w.map (upBy t)) := by
  let E := A.energyMomentum
  let v := sharp A w
  let u := (walk S hw).V (-t:ℝ)
  let f := heatOp E t
  have hi := heatInt (E.diagonal v) (add_nonneg ht ht)
  simp only [show heat (t+t) = fun p => heat t p * heat t p from funext (heatAdd t t)] at hi
  have e : inner ℂ (f v) u = inner ℂ (f v) (f v) := by
    unfold f
    rw [heatSymm E ht,heatSymm E ht,heatPair E v u (heatInt _ ht) (fun p => (heatRange ht p).1)
      ht hi (fun _ hb => orbitWindow S.axioms.w0 (walk S hw) hb ht),
      heatPair E v _ (heatInt _ ht) (fun p => (heatRange ht p).1) ht hi (heatCut E v ht)]
  have diag : ‖u‖^2 = ‖f v‖^2 := by
    unfold u f v E
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)
      (heatOp A.energyMomentum t (sharp A w)),walkValue,walkPair S hw ht ht,
      heatSymm _ ht,← ContinuousLinearMap.comp_apply,heatSemigroup _ ht ht,
      heatDiag _ _ (add_nonneg ht ht)]
    exact orbitLaplace S.axioms.w0 (walk S hw) (add_nonneg ht ht)
  have z : ‖f v-u‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),e,diag,inner_self_eq_norm_sq]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).trans (walkValue S hw t)

theorem heatFixed (w0 : Q.W0) {v : H.carrier} (hv : inner ℂ Q.fields.vacuum.1 v = 0)
    (ht : 0 < t) (fix : heatOp Q.energyMomentum t v = v) : v = 0 := by
  have eq : (∫ p, heat t p ∂Q.energyMomentum.diagonal v) = ‖v‖^2 := by
    have e := heatDiag Q.energyMomentum v ht.le
    rw [fix] at e
    simpa using (congrArg Complex.re e.symm).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  let μ := Q.energyMomentum.diagonal v
  have hi := (integrable_const (μ := μ) (1:ℝ)).sub (heatInt μ ht.le)
  have z : (∫ p, 1 - heat t p ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) (heatInt μ ht.le),integral_const,smul_eq_mul,
      mul_one,eq,massDiag,sub_self]
  have e := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p => sub_nonneg.mpr (heatRange ht.le p).2) hi).mp z
  have no : ∀ᵐ p ∂μ, False := by
    filter_upwards [e,positiveSupport w0 v hv] with p hp hpos
    have lt : heat t p < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (lt_max_of_lt_left hpos))
    exact (sub_pos.mpr lt).ne' hp
  have zero : μ Set.univ = 0 := by simpa using ae_iff.mp no
  have norm := massDiag Q.energyMomentum v
  rw [Measure.real,zero] at norm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using norm.symm))
#print axioms heatWalk
#print axioms heatFixed
end SpectralTransfer
