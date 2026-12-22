import Restricted
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction
namespace SpectralTransfer
set_option maxHeartbeats 180000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t B : ℝ}
    {U : Set Spacetime} {P : Phases T} {ι : Type} {A : ι → PositiveWord C}

theorem optimum (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T) (tr : T.TraceTest)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 ≤ t) :
    IsLUB (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t)
      (⨆ x, sectorNorm P ht x) := by
  let A := catalogue ha b U rationalSites (basisTokens r)
  have hv : ∀ i, chronological (A i) := fun i => i.ordered ha
  constructor
  · exact (ratioUpper r P ad hv hh.le ht).mpr (phaseToTable r ad hv hh.le ht (supUpper P ht))
  intro B bd
  obtain ⟨z,mem⟩ := ratiosExist r P ad tr ha hb op hp zero hh t
  have le := bd mem
  obtain ⟨J,inst,u,c,pos,rfl⟩ := mem
  have nonneg : 0 ≤ B := (div_nonneg (tableNonneg r P ad
    (v := A ∘ u) (fun i => hv (u i)) c hh.le ht) pos.le).trans le
  apply (phaseSup P ht).2
  rintro _ ⟨x,rfl⟩
  apply restrictedNorm _ ht nonneg
  rcases ht.eq_or_lt with e|ht'
  · subst t
    have big : 1 ≤ B := by rwa [div_self pos.ne'] at le
    intro v _
    rw [energyZero]
    exact le_mul_of_one_le_left (sq_nonneg _) big
  exact compareUpper r P ad ha hb op hp zero hh ht' bd nonneg x

theorem continuumOptimum {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (P : Phases T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 ≤ t) :
    sSup (mixedRatios T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h t)
      = (⨆ x, sectorNorm P ht x) ∧
    ‖restrictedHeat (selectedSource P).axioms ht‖ ≤
      sSup (mixedRatios T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h t) := by
  have ex := ratiosExist c.reconstruction P c.adjoints c.trace ha hb op hp zero hh t
  have lub := optimum c.reconstruction P c.adjoints c.trace ha hb op hp zero hh ht
  rw [lub.csSup_eq ex]
  exact ⟨rfl,supSelected P ht⟩
#print axioms optimum
#print axioms continuumOptimum
end SpectralTransfer
