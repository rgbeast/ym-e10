import Witness
import ComplexForm
import YangMills.PerturbativeMatching
noncomputable section
open YangMills YangMills.Wilson YangMills.PerturbativeMatching
namespace SpectralTransfer
variable {G : GaugeGroup} {run : Construction G} (m : MatchedRun run)
    (p : ℕ → ℕ) (hp : StrictMono p) {a b h δ : ℝ} {U : Set Spacetime} {y : Spacetime}

/-- Exponential transfer on exactly the run's designated refinement.
    The local readings use only the unselected table on rational sites,
    with one token for each element of a basis in each grade. -/
theorem matchedTransfer (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h)
    (mix : MixedDecayBound (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h δ) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ :=
  continuumSamples (m.refinement p hp).continuum ha hb op hy zero hh mix

theorem matchedTail (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (hd : 0 ≤ δ)
    (mix : MixedTail (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h δ) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ := by
  let c := (m.refinement p hp).continuum
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (catalogue ha b U rationalSites (basisTokens c.reconstruction))
    (fun u => u.ordered ha)
  exact matchedTransfer m p hp ha hb op hy zero hh (fromTail c.reconstruction L hh.le hd mix)

theorem matchedDelay {t : ℝ} (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (ht : 0 < t) (hd : 0 ≤ δ)
    (mix : TableBound (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction))
        h t (Real.exp (-δ*t))) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ := by
  let c := (m.refinement p hp).continuum
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (catalogue ha b U rationalSites (basisTokens c.reconstruction))
    (fun u => u.ordered ha)
  exact matchedTransfer m p hp ha hb op hy zero hh
    (delayToMixed c.reconstruction L hh ht hd (tableLocal mix))

theorem matchedOptimum {t : ℝ} (P : Reconstruction.Phases (run.refine p hp).hierarchy)
    (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (ht : 0 ≤ t) :
    sSup (mixedRatios (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h t)
      = (⨆ x, sectorNorm P ht x) ∧
    ‖restrictedHeat (selectedSource P).axioms ht‖ ≤
      sSup (mixedRatios (run.refine p hp).hierarchy m.lattice
        (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h t) :=
  continuumOptimum (m.refinement p hp).continuum P ha hb op hy zero hh ht

/-- The same refinement supplies separation, totality, centering by
    differences, and the transfer. No auxiliary reconstruction is requested. -/
theorem matchedWitness (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) :
    let T := (run.refine p hp).hierarchy
    let r := (m.refinement p hp).continuum.reconstruction
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens r) =>
      ObservablePhases.signature T x (w.word ha).w) ∧
    (Submodule.span ℂ (Set.range (samplesV T.theory r ha b U))).topologicalClosure = ⊤ ∧
    (Submodule.span ℂ (Set.range (differencesV T.theory r ha b U h))).topologicalClosure =
      complementSpace T.theory ∧
    (MixedDecayBound T m.lattice (catalogue ha b U rationalSites (basisTokens r)) h δ →
      SelectedPhaseDecayBound T.theory δ) :=
  continuumWitness (m.refinement p hp).continuum ha hb op hy zero hh

theorem matchedRate {t : ℝ} {v : PositiveWord run.family} (hv : chronological v)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (x : Option (run.refine p hp).hierarchy.Character) :
    let T := (run.refine p hp).hierarchy
    0 ≤ difference T m.lattice v h t x ∧
    (1+t)^2 * difference T m.lattice v h t x ≤ (1+2*h)^2 * term T m.lattice v 0 0 1 x :=
  individualRate (m.refinement p hp).continuum hv hh ht x

#check matchedTransfer
#check matchedWitness
#print axioms matchedWitness
#print axioms matchedRate
#check matchedOptimum
#print axioms matchedTransfer
#print axioms matchedTail
#print axioms matchedDelay
#print axioms matchedOptimum
end SpectralTransfer
