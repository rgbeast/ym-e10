import Tube
import Raw
import Continuum

noncomputable section
open YangMills YangMills.Wilson
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {A : ι → PositiveWord C} {h t δ : ℝ}

/-- The outstanding contour construction for the chosen local family. -/
def AnalyticInput (T : Hierarchy C) (D : WilsonData R C) (A : ι → PositiveWord C) :=
  ∀ P : Reconstruction.Phases T, Nonempty (TubeInput P D A)

theorem analyticLocal (a : AnalyticInput T D A) : LocalInput T D A := by
  intro P
  obtain ⟨L⟩ := a P
  exact ⟨L.laplace⟩

theorem continuumDecay {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (a : AnalyticInput T D A) (hh : 0 < h) (hd : 0 < δ)
    (mixed : MixedTail T D A h δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := a P
  exact tubeTransfer c.reconstruction L hh hd mixed

theorem continuumWindow {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (a : AnalyticInput T D A) (hh : 0 < h) (ht : 0 < t) (hd : 0 ≤ δ)
    (mixed : LocalBound T D A h t δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := a P
  exact localTransfer c.reconstruction L.laplace hh ht hd mixed
#print axioms continuumDecay
#print axioms continuumWindow
end SpectralTransfer
