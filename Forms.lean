import Rates
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 240000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J]

def entry (T : Hierarchy C) (D : WilsonData R C) (v w : PositiveWord C)
    (h t : ℝ) (z : ℂ) (p : Option T.Character) :=
  crossTerm T D v w 0 t z p + crossTerm T D v w h t (-z) p +
    (crossTerm T D v w 0 (t+h) (-z) p + crossTerm T D v w h (t+h) z p)

def quadratic (T : Hierarchy C) (D : WilsonData R C) (v : J → PositiveWord C)
    (c : J → ℂ) (h t : ℝ) (p : Option T.Character) :=
  ∑ i, ∑ j, entry T D (v i) (v j) h t (conj (c i) * c j) p

theorem readSum (D : WilsonData R C) {f : J → Option T.Character → ℝ} (hf : ∀ i, Reading T (f i)) :
    Reading T (fun p => ∑ i, f i p) := by
  classical
  suffices ∀ s : Finset J, Reading T (fun p => ∑ i ∈ s, f i p) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let w : PositiveWord C := ⟨⟨[],by simp⟩, by simp⟩
    have hz := termReading T D w (s := 0) (t := 0) le_rfl le_rfl 0
    unfold term at hz
    simpa using hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hf i) ih

theorem quadraticReading (v : J → PositiveWord C) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (quadratic T D v c h t) := by
  unfold quadratic
  apply readSum (D := D)
  intro i
  apply readSum (D := D)
  intro j
  exact .add (.add (crossReading T D _ _ le_rfl ht _) (crossReading T D _ _ hh ht _))
    (.add (crossReading T D _ _ le_rfl (add_nonneg ht hh) _)
      (crossReading T D _ _ hh (add_nonneg ht hh) _))

def shiftSharp (A : WightmanTheory H T.labels) (v : PositiveWord C) (s : ℝ) :=
  sharp A ((pointsOf T v).map (upBy s))

def inc (A : WightmanTheory H T.labels) (v : PositiveWord C) (h t : ℝ) :=
  shiftSharp A v t - shiftSharp A v (t+h)

def packetVector (A : WightmanTheory H T.labels) (v : J → PositiveWord C) (c : J → ℂ)
    (h t : ℝ) := ∑ i, c i • inc A (v i) h t

theorem crossGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v w : PositiveWord C} (hv : chronological v) (hw : chronological w)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ObservablePhases.read T (some x) (crossWord D v w s t) =
      inner ℂ (shiftSharp A v s) (shiftSharp A w t) := by
  have ha := upAbove (pointsAbove (T := T) hv) hs
  have hb := upAbove (pointsAbove (T := T) hw) ht
  have ho : ordered ((crossWord D v w s t).map (encode T)) := by
    rw [crossEncode S ad]; exact gramOrder ha hb
  rw [readValue S _ ho,crossEncode S ad,← sharpGram S ha hb]
  rfl

theorem entryGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v w : PositiveWord C} (hv : chronological v) (hw : chronological w)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (z : ℂ) :
    entry T D v w h t z (some x) = (z * inner ℂ (inc A v h 0) (inc A w h t)).re := by
  unfold entry crossTerm inc
  rw [crossGram S ad hv hw le_rfl ht,crossGram S ad hv hw hh ht,
      crossGram S ad hv hw le_rfl (add_nonneg ht hh),crossGram S ad hv hw hh (add_nonneg ht hh),
      zero_add,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [mul_sub,Complex.sub_re,neg_mul,Complex.neg_re]
  ring

theorem quadraticGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v : J → PositiveWord C} (hv : ∀ i, chronological (v i)) (c : J → ℂ)
    (hh : 0 ≤ h) (ht : 0 ≤ t) :
    quadratic T D v c h t (some x) =
      (inner ℂ (packetVector A v c h 0) (packetVector A v c h t)).re := by
  unfold packetVector
  rw [sum_inner]
  simp only [quadratic,inner_sum,inner_smul_left,inner_smul_right,
    Complex.re_sum,← mul_assoc,entryGram S ad (hv _) (hv _) hh ht]
  simp only [mul_comm (c _) (conj _)]
#print axioms quadraticGram
end SpectralTransfer
