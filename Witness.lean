import Differences
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction YangMills.Wilson.ObservablePhases
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h δ : ℝ}
    {U : Set Spacetime} {values : PeriodPointTable C} {volumes : ℕ → ℕ}

/-- One and the same catalogue supplies the separating signatures, the total
family of local vectors, the centered generators and the mixed decay test. -/
theorem continuumWitness (c : ContinuumLimit D values volumes T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) :
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens c.reconstruction) =>
      signature T x (w.word ha).w) ∧
    (Submodule.span ℂ (Set.range (samplesV T.theory c.reconstruction ha b U))).topologicalClosure = ⊤ ∧
    (Submodule.span ℂ (Set.range (differencesV T.theory c.reconstruction ha b U h))).topologicalClosure =
      complementSpace T.theory ∧
    (MixedDecayBound T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h δ →
      SelectedPhaseDecayBound T.theory δ) := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact ⟨catalogueSeparates c.reconstruction P c.adjoints c.phaseCorrelations ha hb op hp zero,
    catalogueDense (selectedSource P) c.reconstruction c.adjoints ha hb op hp zero,
    differencesDense (selectedSource P) c.reconstruction c.adjoints ha hb op hp zero hh,
    continuumSamples c ha hb op hp zero hh⟩

#print axioms continuumWitness
end SpectralTransfer
