import JointCut
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 235000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J] {v : J → PositiveWord C}

def rawEntry (T : Hierarchy C) (D : WilsonData R C) (v w : PositiveWord C)
    (h t : ℝ) (z : ℂ) (p : Option T.Character) :=
  z * ObservablePhases.read T p (crossWord D v w 0 t) +
  (-z) * ObservablePhases.read T p (crossWord D v w h t) +
  ((-z) * ObservablePhases.read T p (crossWord D v w 0 (t+h)) +
    z * ObservablePhases.read T p (crossWord D v w h (t+h)))

def rawQuadratic (T : Hierarchy C) (D : WilsonData R C) (v : J → PositiveWord C)
    (c : J → ℂ) (h t : ℝ) (p : Option T.Character) :=
  ∑ i, ∑ j, rawEntry T D (v i) (v j) h t (conj (c i) * c j) p

theorem rawGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    rawQuadratic T D v c h t (some x) =
      inner ℂ (packetVector A v c h 0) (packetVector A v c h t) := by
  unfold packetVector
  rw [sum_inner]
  simp only [rawQuadratic,inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold rawEntry inc
  rw [crossGram S ad (hv i) (hv j) le_rfl ht,crossGram S ad (hv i) (hv j) hh ht,
    crossGram S ad (hv i) (hv j) le_rfl (add_nonneg ht hh),
    crossGram S ad (hv i) (hv j) hh (add_nonneg ht hh),
    zero_add,inner_sub_left,inner_sub_right,inner_sub_right]
  ring

theorem imaginaryReading (T : Hierarchy C) (D : WilsonData R C)
    (v : J → PositiveWord C) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (fun p => (rawQuadratic T D v c h t p).im) := by
  simp only [rawQuadratic,Complex.im_sum]
  apply readSum (D := D)
  intro i
  apply readSum (D := D)
  intro j
  have im (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) :
      Reading T (fun p => (z * ObservablePhases.read T p (crossWord D (v i) (v j) s t)).im) := by
    have e : (fun p => (z * ObservablePhases.read T p (crossWord D (v i) (v j) s t)).im) =
        crossTerm T D (v i) (v j) s t (-Complex.I*z) := by
      funext p
      simp only [crossTerm,mul_assoc,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
    rw [e]
    exact crossReading T D (v i) (v j) hs ht _
  simp only [rawEntry,Complex.add_im]
  exact .add (.add (im _ _ le_rfl ht _) (im _ _ hh ht _))
    (.add (im _ _ le_rfl (add_nonneg ht hh) _) (im _ _ hh (add_nonneg ht hh) _))

theorem quadraticReal (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (p : Option T.Character) :
    rawQuadratic T D v c h t p = (quadratic T D v c h t p : ℂ) := by
  have zero (x : T.Character) : (rawQuadratic T D v c h t (some x)).im = 0 := by
    let S := P.source x
    have e := orbitWindow S.axioms.w0 (packetWalk S hv c hh) MeasurableSet.univ ht
    rw [(P.phaseTheory x).2.energyMomentum.univ,ContinuousLinearMap.id_apply] at e
    rw [rawGram S ad hv c hh ht,← packetWalkValue S hv c hh t,e,Complex.ofReal_im]
  apply Complex.ext
  · simp only [rawQuadratic,Complex.re_sum,rawEntry,Complex.add_re,Complex.ofReal_re]
    rfl
  rw [Complex.ofReal_im]
  cases p with
  | some x => exact zero x
  | none =>
    have e := (resolve r (imaginaryReading T D v c hh ht)).2
    simpa only [zero,integral_zero] using e.symm
#print axioms quadraticReal
end SpectralTransfer
