import Band
noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

abbrev diagonal (P : Reconstruction.Phases T) (x : T.Character)
    (v : (P.phaseTheory x).1.carrier) := (P.phaseTheory x).2.energyMomentum.diagonal v

/-- Only the single-word Euclidean diagonal and local approximation remain.
    The Laplace representation refers to the actual W0 energy-momentum measure. -/
structure WickData (P : Reconstruction.Phases T)
    (D : WilsonData R C) (A : ι → PositiveWord C) where
  V : ∀ x, ι → (P.phaseTheory x).1.carrier
  pair : ∀ x i s t, 0 ≤ s → 0 ≤ t →
    (ObservablePhases.read T (some x) (pairWord D (A i) s t)).re =
      ∫ p, heat (s+t) p ∂(diagonal P x (V x i))

structure LaplaceData (P : Reconstruction.Phases T) (D : WilsonData R C)
    (A : ι → PositiveWord C) extends WickData P D A where
  approx : ∀ x w, ((P.phaseTheory x).2.fields.vector w).1 ∈
    (Submodule.span ℂ (Set.range (V x))).topologicalClosure

theorem laplaceDifference (L : WickData P D A) (hh : 0 ≤ h)
    (i : ι) (x : T.Character) {t : ℝ} (ht : 0 ≤ t) :
    difference T D (A i) h t (some x) = ∫ p, kernel h t p ∂(diagonal P x (L.V x i)) := by
  let μ := diagonal P x (L.V x i)
  unfold difference term
  simp only [one_mul,neg_mul,Complex.neg_re]
  rw [L.pair x i 0 t le_rfl ht,L.pair x i h t hh ht,
      L.pair x i 0 (t+h) le_rfl (add_nonneg ht hh),
      L.pair x i h (t+h) hh (add_nonneg ht hh),zero_add,zero_add]
  have ia := heatInt μ ht
  have ib : Integrable (fun p => -heat (h+t) p) μ := (heatInt μ (add_nonneg hh ht)).neg
  have ic : Integrable (fun p => -heat (t+h) p) μ := (heatInt μ (add_nonneg ht hh)).neg
  have id' := heatInt μ (add_nonneg hh (add_nonneg ht hh))
  rw [← integral_neg, ← integral_neg, ← integral_add ia ib, ← integral_add ic id',
    ← integral_add (show Integrable (fun p => heat t p + -heat (h+t) p) μ from ia.add ib)
      (show Integrable (fun p => -heat (t+h) p + heat (h+(t+h)) p) μ from ic.add id')]
  apply integral_congr_ae
  filter_upwards with p
  simp only [kernel,weight,heatAdd]
  ring

/-- Open-positive phase measure upgrades a mixed exponential rate to sharp
    contraction of every single phase difference at every positive time. -/
theorem sharpLaplace (r : T.Reconstructed) (L : WickData P D A) (hh : 0 ≤ h)
    (m : MixedDecayBound T D A h δ) (i : ι) (x : T.Character) (t : ℝ) (ht : 0 ≤ t) :
    difference T D (A i) h t (some x) ≤ Real.exp (-δ*t) * difference T D (A i) h 0 (some x) := by
  let _ := r.normalized
  let _ := r.fullSupport
  let F (s : ℝ) (y : T.Character) := difference T D (A i) h s (some y)
  have cont (s) (hs : 0 ≤ s) : Continuous (F s) :=
    (resolve r (differenceReading T D (A i) hh hs)).1
  by_contra! bad
  have pos : 0 ≤ F 0 x := by
    unfold F
    rw [laplaceDifference L hh i x le_rfl]
    exact integral_nonneg fun p => mul_nonneg (heatRange le_rfl p).1 (sq_nonneg _)
  have existsb : ∃ b : ℝ, Real.exp (-δ*t) < b ∧ b * F 0 x < F t x := by
    rcases pos.eq_or_lt with e|p
    · refine ⟨Real.exp (-δ*t)+1, by linarith, ?_⟩
      change Real.exp (-δ*t) * F 0 x < F t x at bad
      rwa [← e, mul_zero] at bad ⊢
    · obtain ⟨b,hb,hu⟩ := exists_between ((lt_div_iff₀ p).mpr bad)
      exact ⟨b,hb,(lt_div_iff₀ p).mp hu⟩
  obtain ⟨b,hb,hu⟩ := existsb
  let g (y : T.Character) := max (F t y - b * F 0 y) 0
  have gc : Continuous g := ((cont t ht).sub (continuous_const.mul (cont 0 le_rfl))).max
    continuous_const
  have gi := gc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
    (HasCompactSupport.of_compactSpace _)
  have gx : 0 < g x := lt_of_lt_of_le (sub_pos.mpr hu) (le_max_left _ _)
  have gp := integral_pos_of_integrable_nonneg_nonzero gc gi
    (show 0 ≤ g from fun y => le_max_right _ _) gx.ne'
  obtain ⟨M,hM⟩ := m i
  obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => difference T D (A i) h (n*t) none)
    (Real.exp_pos (-δ*t)).le ⟨M,fun j => by
      rw [← Real.exp_nat_mul,show ((2^j:ℕ):ℝ)*(-δ*t) = -δ*(((2^j:ℕ):ℝ)*t) by ring]
      exact hM _ (by positivity)⟩ b hb _ gp
  apply hk.not_ge
  have hn : 0 ≤ ((2^k:ℕ):ℝ)*t := by positivity
  rw [← (resolve r (differenceReading T D (A i) hh hn)).2,← integral_const_mul]
  refine integral_mono (gi.const_mul _) ((cont _ hn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  intro y
  change b^(2^k:ℕ) * max (difference T D (A i) h t (some y) -
    b * difference T D (A i) h 0 (some y)) 0 ≤ difference T D (A i) h _ (some y)
  rw [laplaceDifference L hh i y ht,laplaceDifference L hh i y le_rfl,laplaceDifference L hh i y hn]
  exact integralDom _ hh ht ((Real.exp_pos _).le.trans hb.le) _
#print axioms sharpLaplace

def band (δ : ℝ) := {p : Spacetime | 0 < time p ∧ time p < δ}

theorem measurableBand (δ : ℝ) : MeasurableSet (band δ) := by
  have c : Continuous time := by unfold time; fun_prop
  exact (isOpen_lt continuous_const c).measurableSet.inter
    (isOpen_lt c continuous_const).measurableSet

theorem phaseBand (r : T.Reconstructed) (L : WickData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) (i : ι) (x : T.Character) :
    diagonal P x (L.V x i) (band δ) = 0 := by
  suffices e : ∀ᵐ p ∂diagonal P x (L.V x i), p ∉ band δ by
    simpa using ae_iff.mp e
  refine noBand _ hh ⟨difference T D (A i) h 0 (some x),fun n => ?_⟩
  rw [← laplaceDifference L hh.le i x (by positivity),← Real.exp_nat_mul,
    show (n:ℝ)*(-δ) = -δ*(n*1) by ring]
  exact sharpLaplace r L hh.le m i x _ (by positivity)
#print axioms phaseBand
end SpectralTransfer
