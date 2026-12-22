import Boundary
noncomputable section
open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {n : ℕ} {δ : ℝ}

def fromWick (P : Phases T) (ad : D.AdjointOn T)
    (v : ι → PositiveWord C) (order : ∀ i, chronological (v i)) : WickData P D v where
  V x i := sharp (P.phaseTheory x).2 (pointsOf T (v i))
  pair x i s t hs ht := by
    rw [wickIdentity (P.source x) ad (order i) hs ht]
    exact orbitLaplace (P.source x).axioms.w0 (walk (P.source x) (pointsAbove (order i)))
      (add_nonneg hs ht)

def annihilates (A : WightmanTheory H T.labels) (δ : ℝ) (v : List (Letter T)) :=
  A.energyMomentum.projection (band δ) (sharp A v) = 0

theorem bandWords (S : PhaseSource T x H A)
    (all : ∀ (n : ℕ) (l : Fin n → T.labels.carrier) (r : ℝ), 0 < r →
      ∀ p, A.energyMomentum.projection (band δ) (state A l (height n) r p) = 0) :
    SelectedPhaseDecayBound A δ := by
  let J := A.energyMomentum.projection (band δ)
  have hw (w : List (T.labels.carrier × TestFunction)) :
      J (A.fields.vector w).1 = 0 := by
    have g := boundaryProjection S (fun i => (w.get i).1) (fun i => (w.get i).2)
      (heightGood w.length) (all _ _)
    simp only [physical,Prod.mk.eta,List.ofFn_get] at g
    exact g
  have w1 := S.axioms.w1.domain
  have sub : A.fields.domain ≤ J.ker := by
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact hw w
  apply bandToDecay S.axioms.w0
  exact ContinuousLinearMap.ext fun v =>
    closure_minimal (fun _ h => sub h) J.isClosed_ker (w1.denseDomain v)
#print axioms bandWords
end SpectralTransfer
