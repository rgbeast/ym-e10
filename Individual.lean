import Optimum
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}

/-- A single uniform-in-time constant, evaluated at the unshifted word.
    Both the phase and the mixed claims include positivity. -/
theorem individualRate {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) {v : PositiveWord C} (hv : chronological v)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (x : Option T.Character) :
    0 ≤ difference T D v h t x ∧
    (1+t)^2 * difference T D v h t x ≤ (1+2*h)^2 * term T D v 0 0 1 x := by
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (fun _ : Unit => v) (fun _ => hv)
  cases x with
  | none =>
    exact ⟨(mixedContract c.reconstruction L hh () ht).1,mixedRate c.reconstruction L hh ht ()⟩
  | some x =>
    refine ⟨?_,phaseRate L hh ht () x⟩
    rw [laplaceDifference L hh () x ht]
    exact MeasureTheory.integral_nonneg fun p => mul_nonneg (heatRange ht p).1 (sq_nonneg _)
#print axioms individualRate
end SpectralTransfer
