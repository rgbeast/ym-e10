import Physical
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open MeasureTheory YangMills Filter Topology ProbabilityTheory
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem diagTranslate (w0 : Q.W0) (v : H.carrier) (y : Spacetime) :
    Q.energyMomentum.diagonal (Q.translations.operator y v) = Q.energyMomentum.diagonal v := by
  let U := Q.translations
  let L : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(U.operator y).toLinearMap, U.unitary y⟩
  apply Measure.ext_of_charFun
  funext z
  rw [w0.spectralRepresentation,w0.spectralRepresentation]
  have e : Q.translations.operator z (Q.translations.operator y v) =
      Q.translations.operator y (Q.translations.operator z v) := by
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
      Q.translations.add,Q.translations.add,add_comm]
  rw [e]
  exact L.inner_map_map _ _

theorem diagProjection (E : EnergyMomentumMeasure H) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) :
    E.diagonal (E.projection B v) = (E.diagonal v).restrict B := by
  ext A ha
  rw [Measure.restrict_apply ha]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (E.diagonal (E.projection B v)).real A = (E.diagonal v).real (A ∩ B)
  apply Complex.ofReal_injective
  rw [E.diagonalIdentity ha,E.diagonalIdentity (ha.inter hb)]
  have e := ContinuousLinearMap.adjoint_inner_left (E.projection B)
    (E.projection (A ∩ B) v) v
  rw [E.selfAdjoint hb,← ContinuousLinearMap.comp_apply,
    E.intersection hb (ha.inter hb),show B ∩ (A ∩ B) = A ∩ B by ext; simp] at e
  rw [← ContinuousLinearMap.comp_apply,E.intersection ha hb]
  exact e

theorem projectedChar (w0 : Q.W0) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) (y : Spacetime) :
    inner ℂ (Q.energyMomentum.projection B v) (Q.translations.operator y v) =
      charFun ((Q.energyMomentum.diagonal v).restrict B) y := by
  let E := Q.energyMomentum
  let P := E.projection B
  let U := Q.translations.operator y
  have hn : E.diagonal (v-P v) B = 0 := by
    apply (nullProjection E hb _).mpr
    unfold P
    rw [map_sub,← ContinuousLinearMap.comp_apply,E.intersection hb hb,Set.inter_self,sub_self]
  have hk : P (U (v-P v)) = 0 := by
    apply (nullProjection E hb _).mp
    rw [diagTranslate w0]
    exact hn
  have z := ContinuousLinearMap.adjoint_inner_left P (U (v-P v)) v
  have he : ContinuousLinearMap.adjoint P = P := E.selfAdjoint hb
  rw [he,hk,inner_zero_right,map_sub,inner_sub_right,sub_eq_zero] at z
  rw [← diagProjection Q.energyMomentum hb v,w0.spectralRepresentation]
  exact z

def slab (n : ℕ) := {p : Spacetime | |time p| ≤ (n:ℝ)}
theorem timeCont : Continuous time := by unfold time; fun_prop
theorem slabMeas (n : ℕ) : MeasurableSet (slab n) :=
  (isClosed_le timeCont.abs continuous_const).measurableSet
theorem slabMono : Monotone slab :=
  fun _ _ h _ hp => le_trans hp (Nat.cast_le (α := ℝ) |>.mpr h)
theorem slabAll : (⋃ n, slab n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt |time p|
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

theorem slabMGF (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ z, AnalyticAt ℂ (complexMGF time (μ.restrict (slab n))) z := by
  have h : integrableExpSet time (μ.restrict (slab n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun p => Real.exp (t * time p)) (μ.restrict (slab n))
    refine (integrable_const (μ := μ.restrict (slab n)) (Real.exp (|t| * n))).mono'
      (Real.continuous_exp.comp (continuous_const.mul timeCont)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := μ) (slabMeas n)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  intro z
  apply analyticAt_complexMGF
  simp [h]

def pureTime (a : ℝ) : Spacetime := EuclideanSpace.single timeAxis a

theorem imaginaryAxis (f g : ℂ → ℂ) {U : Set ℂ} (hU : IsPreconnected U)
    (ho : (0:ℂ) ∈ U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (eq : ∀ a : ℝ, f (a*Complex.I) = g (a*Complex.I)) :
    Set.EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hU ho
  have lim : Tendsto (fun a : ℝ => (a:ℂ)*Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0)).tendsto.mul_const Complex.I
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simp at ha ⊢
      exact ha
  exact lim.frequently (Frequently.of_forall eq)

structure Orbit (Q : WightmanTheory H Λ) (v : H.carrier) where
  U : Set ℂ
  connected : IsPreconnected U
  contains : ∀ t : ℝ, 0 ≤ t → ((-t:ℝ):ℂ) ∈ U
  V : ℂ → H.carrier
  analytic : ∀ w : H.carrier, AnalyticOnNhd ℂ (fun z => inner ℂ w (V z)) U
  realTime : ∀ a : ℝ, V (a*Complex.I) = Q.translations.operator (pureTime a) v

theorem orbitCutMember (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v) (n : ℕ)
    {t : ℝ} (ht : (t:ℂ) ∈ o.U) :
    (inner ℂ (Q.energyMomentum.projection (slab n) v) (o.V t)).re =
      ∫ p in slab n, Real.exp (t*time p) ∂Q.energyMomentum.diagonal v := by
  let μ := Q.energyMomentum.diagonal v
  have key := imaginaryAxis _ (complexMGF time (μ.restrict (slab n))) o.connected
    (by simpa using o.contains 0 le_rfl) (o.analytic (Q.energyMomentum.projection (slab n) v))
    (fun z _ => slabMGF μ n z) (by
      intro a
      rw [o.realTime, projectedChar w0 (slabMeas n),charFun_apply]
      unfold complexMGF
      apply integral_congr_ae
      filter_upwards with p
      simp [pureTime,EuclideanSpace.inner_single_right,time]
      ring_nf)
  have e := congrArg Complex.re (key ht)
  rw [re_complexMGF_ofReal] at e
  exact e

theorem orbitCut (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ (Q.energyMomentum.projection (slab n) v) (o.V (-t:ℝ))).re =
      ∫ p in slab n, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v :=
  orbitCutMember w0 o n (o.contains t ht)
#print axioms orbitCut

theorem slabLimit (E : EnergyMomentumMeasure H) (v : H.carrier) :
    Tendsto (fun n => E.projection (slab n) v) atTop (𝓝 v) := by
  let μ := E.diagonal v
  have ht := tendsto_setIntegral_of_monotone slabMeas slabMono
    ((integrable_const (μ := μ) (1:ℝ)).integrableOn (s := ⋃ n, slab n))
  simp only [slabAll,setIntegral_const, smul_eq_mul, mul_one] at ht
  have total : μ.real Set.univ = ‖v‖^2 := by
    have eq := E.diagonalIdentity MeasurableSet.univ v
    rw [E.univ,ContinuousLinearMap.id_apply] at eq
    exact (congrArg Complex.re eq).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have e (n : ℕ) : ‖E.projection (slab n) v - v‖^2 =
      μ.real Set.univ - μ.real (slab n) := by
    have h := E.diagonalIdentity (slabMeas n) v
    have z := E.diagonalIdentity MeasurableSet.univ (E.projection (slab n) v)
    rw [E.univ,ContinuousLinearMap.id_apply,diagProjection E (slabMeas n),
      Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at z
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),← h,← inner_self_eq_norm_sq (𝕜 := ℂ)
      (E.projection (slab n) v)]
    change ‖v‖^2 - 2 * (↑(μ.real (slab n)) : ℂ).re +
      (inner ℂ (E.projection (slab n) v) (E.projection (slab n) v)).re = _
    rw [← z,Complex.ofReal_re,Complex.ofReal_re,total]
    unfold Measure.real μ
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun n => ‖E.projection (slab n) v - v‖^2) atTop (𝓝 0) := by
    simp only [e]
    simpa using ht.const_sub (μ.real Set.univ)
  simpa using lim.sqrt

theorem orbitLaplace (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ v (o.V (-t:ℝ))).re = ∫ p, heat t p ∂Q.energyMomentum.diagonal v := by
  let μ := Q.energyMomentum.diagonal v
  have lim := (Complex.continuous_re.tendsto _).comp
    ((slabLimit Q.energyMomentum v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := o.V (-t:ℝ))))
  have aux : Integrable (fun p => Real.exp (-t*time p)) μ := by
    apply (heatInt μ ht).congr
    filter_upwards [coneSupport w0 v] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  have rhs := tendsto_setIntegral_of_monotone slabMeas slabMono
    (aux.integrableOn (s := ⋃ n,slab n))
  rw [slabAll,setIntegral_univ] at rhs
  have eq : (∫ p, heat t p ∂μ) = ∫ p, Real.exp (-t*time p) ∂μ := by
    apply integral_congr_ae
    filter_upwards [coneSupport w0 v] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  rw [eq]
  exact tendsto_nhds_unique (lim.congr' (Eventually.of_forall (fun n => orbitCut w0 o n ht))) rhs
#print axioms orbitLaplace
end SpectralTransfer
