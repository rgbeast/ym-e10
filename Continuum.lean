import Physical
import YangMills.Existence

noncomputable section
open YangMills YangMills.Wilson
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {A : ι → PositiveWord C} {h δ : ℝ}

def LocalInput (T : Hierarchy C) (D : WilsonData R C) (A : ι → PositiveWord C) :=
  ∀ P : Reconstruction.Phases T, Nonempty (LaplaceData P D A)

theorem continuumTransfer {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (analytic : LocalInput T D A) (hh : 0 < h) (mix : MixedDecayBound T D A h δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := analytic P
  exact physicalTransfer c.reconstruction L hh mix

theorem runTransfer {run : Construction G} (rc : run.Realizes R)
    (p : ℕ → ℕ) (hp : StrictMono p) (B : ι → PositiveWord run.family)
    (hh : 0 < h) :
    ∃ lattice : WilsonData R run.family,
      let T := (run.refine p hp).hierarchy
      LocalInput T lattice B → MixedDecayBound T lattice B h δ →
        SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨_,lattice,values,_,limits⟩ := rc
  exact ⟨lattice,fun analytic mix => continuumTransfer (limits p hp) analytic hh mix⟩
#print axioms continuumTransfer
#print axioms runTransfer
end SpectralTransfer
