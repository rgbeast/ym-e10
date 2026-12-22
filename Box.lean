import Locality
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {a b δ τ : ℝ} {U : Set Spacetime}

def boxed (T : Hierarchy C) (a b : ℝ) (U : Set Spacetime) :
    BoxWord T a b U → PositiveWord C := fun v => v.val.val

theorem boxPhase (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (localGap : ∀ v : BoxWord T a b U, annihilates A δ (pointsOf T v.val.val)) :
    SelectedPhaseDecayBound A δ := by
  apply slabPhase S r ha hb
  intro v
  have hf : flat a b (pointsOf T v.val) := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    exact ⟨by simp [encode,eraseTime,time],v.property.2 u hu⟩
  have init (u : List (Letter T)) (hu : above u) (ht : flat a b u) (hi : insideBox U u) :
      annihilates A δ u := by
    obtain ⟨j,e⟩ := localWitness r hu ht hi
    exact e ▸ localGap j
  exact releaseSites S (turnTwice S r ad) op hp zero init (v := []) (w := pointsOf T v.val)
    (by simp [insideBox]) (pointsAbove v.property.1) hf

theorem boxTransfer (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) (mix : MixedDecayBound T D (boxed T a b U) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (boxed T a b U) (fun v => v.val.property.1)
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply boxPhase (P.source T.selected) r ad ha hb op hp zero
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L ht mix v T.selected)

/-- All local token words. The only estimate is at the unselected table. -/
theorem continuumBox {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) (mix : MixedDecayBound T D (boxed T a b U) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact boxTransfer c.reconstruction P c.adjoints ha hb op hp zero ht mix
#print axioms continuumBox
end SpectralTransfer
