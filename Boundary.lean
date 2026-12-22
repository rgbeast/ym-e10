import Slices
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {r : ℝ} {h : Fin n → ℝ}

def physical (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) :=
  (A.fields.vector (List.ofFn fun i => (l i,f i))).1

def dagger (A : WightmanTheory H T.labels) (a : T.labels.carrier × TestFunction) :=
  (A.adjointLabel a.1,conjugateTest a.2)

theorem vacuumProduct (S : PhaseSource T x H A)
    (v w : List (T.labels.carrier × TestFunction)) :
    inner ℂ (A.fields.vector v).1 (A.fields.vector w).1 =
    inner ℂ A.fields.vacuum.1 (A.fields.vector (v.reverse.map (dagger A) ++ w)).1 := by
  induction v generalizing w with
  | nil => simp [FieldSystem.vector]
  | cons a v ih =>
    rw [FieldSystem.vector,S.axioms.w1.adjoint]
    simpa [dagger,FieldSystem.vector] using ih (dagger A a :: w)

theorem vacuumTwin (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) :
    A.fields.vacuumExpectation (twin A.adjointLabel l l) (twin conjugateTest f g) =
    inner ℂ (physical A l f) (physical A l g) := by
  unfold physical FieldSystem.vacuumExpectation
  rw [vacuumProduct S,← twinList]
  apply congrArg (fun z => inner ℂ A.fields.vacuum.1 (A.fields.vector z).1)
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases <;> simp [dagger]

theorem pairIntegral {u v : Points n → H.carrier} (hu : Integrable u) (hv : Integrable v) :
    inner ℂ (∫ p, u p) (∫ q, v q) = ∫ p, ∫ q, inner ℂ (u p) (v q) := by
  rw [← inner_conj_symm,← integral_inner hu,← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  rw [inner_conj_symm,integral_inner hv]

theorem scalarLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (hh : Good h) :
    Tendsto (fun r => inner ℂ (packetState A l f h r) (packetState A l g h r))
      (𝓝[>] (0:ℝ)) (𝓝 (inner ℂ (physical A l f) (physical A l g))) := by
  let L := twin A.adjointLabel l l
  let Ht := twin Neg.neg h h
  obtain ⟨F,hF,ht⟩ := S.tensor _ L (twin conjugateTest f g)
  rw [← vacuumTwin S,← ht]
  apply (S.boundary _ L Ht (twinStrict hh) F).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  unfold packetState
  rw [packIntegral _ (S.integrable _ L Ht (twinStrict hh) r pos F),
    pairIntegral (H := H) (packetIntegrable S l f hh pos) (packetIntegrable S l g hh pos)]
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards with q
  rw [hF,tensorPair,inner_smul_left,inner_smul_right,stateGram S l hh pos,onSlice]
  unfold L Ht
  ring

def shiftedTests (A : WightmanTheory H T.labels) (b : Spacetime)
    (f : Fin n → TestFunction) := fun i => A.poincare.onTests (A.poincare.pureTranslation b) (f i)

theorem wordsMove (S : PhaseSource T x H A) (b : Spacetime)
    (w : List (T.labels.carrier × TestFunction)) :
    A.translations.operator b (A.fields.vector w).1 =
    (A.fields.vector (w.map fun a =>
      (a.1,A.poincare.onTests (A.poincare.pureTranslation b) a.2))).1 := by
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact S.axioms.w2.vacuumInvariant _
  | cons a w ih =>
    rw [FieldSystem.vector,S.axioms.w2.fieldCovariance,S.translations]
    simp only [List.map_cons,FieldSystem.vector]
    exact congrArg (fun u => (A.fields.field a.1
      (A.poincare.onTests (A.poincare.pureTranslation b) a.2) u).1) (Subtype.ext ih)

theorem physicalMove (S : PhaseSource T x H A) (b : Spacetime)
    (l : Fin n → T.labels.carrier) (f : Fin n → TestFunction) :
    A.translations.operator b (physical A l f) = physical A l (shiftedTests A b f) := by
  unfold physical
  rw [wordsMove S,List.map_ofFn]
  rfl

def everywhere (n : ℕ) (b : Spacetime) : Points n := WithLp.toLp 2 (fun _ => b)

theorem packetMove (S : PhaseSource T x H A) (b : Spacetime)
    (l : Fin n → T.labels.carrier) (f : Fin n → TestFunction) (hh : Good h) (hr : 0 < r) :
    A.translations.operator b (packetState A l f h r) =
      packetState A l (shiftedTests A b f) h r := by
  unfold packetState
  rw [← (A.translations.operator b).integral_comp_comm (packetIntegrable S l f hh hr)]
  symm
  rw [← integral_add_right_eq_self _ (everywhere n b)]
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul]
  have e : Hierarchy.tensorTest (shiftedTests A b f) (p+everywhere n b) =
      Hierarchy.tensorTest f p := by
    apply Finset.prod_congr rfl
    intro i _
    rw [shiftedTests,A.poincare.pullback,(A.poincare.translationCoordinates b).1,
      (A.poincare.translationCoordinates b).2,inv_one,PiLp.add_apply]
    change f i (p i+b-b) = _
    rw [add_sub_cancel_right]
  rw [e]
  unfold state
  rw [← sharpMove S (rowAbove l hh hr p),List.map_ofFn]
  rfl

theorem boundaryProjection (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (hh : Good h) {δ : ℝ}
    (gap : ∀ r, 0 < r → ∀ p, A.energyMomentum.projection (band δ) (state A l h r p) = 0) :
    A.energyMomentum.projection (band δ) (physical A l f) = 0 := by
  apply passBand S.axioms.w0 (fun j => packetState A l f h (scaleN j).val)
  · intro j
    unfold packetState
    rw [← (A.energyMomentum.projection _).integral_comp_comm
      (packetIntegrable S l f hh (scaleN j).property)]
    simp only [map_smul,gap _ (scaleN j).property,smul_zero,integral_zero]
  intro b
  have hlim : Tendsto (fun j => (scaleN j).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scaleLimit,Eventually.of_forall fun j => (scaleN j).property⟩
  rw [physicalMove S]
  apply ((scalarLimit S l f (shiftedTests A b f) hh).comp hlim).congr'
  exact Eventually.of_forall fun j => by dsimp only [Function.comp_apply]; rw [packetMove S b l f hh (scaleN j).property]
#print axioms boundaryProjection
end SpectralTransfer
