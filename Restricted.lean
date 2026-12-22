import Semigroup
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {H : HilbertSpace} {t B : ℝ} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C} {P : Phases T}

def complementSpace (Q : WightmanTheory H Λ) := (innerSL ℂ Q.fields.vacuum.1).ker

def restrictedHeat (ax : Q.Axioms) (ht : 0 ≤ t) :
    (complementSpace Q) →L[ℂ] (complementSpace Q) :=
  (heatOp Q.energyMomentum t).restrict (by
    intro v hv
    change inner ℂ Q.fields.vacuum.1 (heatOp Q.energyMomentum t v) = 0
    rw [← heatSymm _ ht,heatVacuum ax ht]
    exact hv)

theorem restrictedPair (ax : Q.Axioms) (ht : 0 ≤ t) (v : complementSpace Q) :
    inner ℂ v (restrictedHeat ax ht v) = (energyForm Q v.val t:ℂ) := by
  rw [energyHeat ax.w0]
  exact heatDiag Q.energyMomentum v.val ht

theorem restrictedUpper (ax : Q.Axioms) (ht : 0 ≤ t) :
    PhaseBound Q t ‖restrictedHeat ax ht‖ := by
  intro v hv
  let w : complementSpace Q := ⟨v,hv⟩
  let L := restrictedHeat ax ht
  calc
    energyForm Q v t = (inner ℂ w (L w)).re := by rw [restrictedPair]; rfl
    _ ≤ ‖inner ℂ w (L w)‖ := Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖L w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖L‖ * ‖w‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ = ‖L‖ * ‖w‖^2 := by ring

theorem restrictedNorm (ax : Q.Axioms) (ht : 0 ≤ t) (hB : 0 ≤ B) (bd : PhaseBound Q t B) :
    ‖restrictedHeat ax ht‖ ≤ B := by
  apply normByForm _ (fun v => energyForm Q v.val t) (restrictedPair ax ht) hB
  intro v
  have pos : 0 ≤ energyForm Q v.val t := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [abs_of_nonneg pos]
  exact bd v.val v.property

def sectorNorm (P : Phases T) (ht : 0 ≤ t) (x : T.Character) :=
  ‖restrictedHeat (P.source x).axioms ht‖

theorem phaseSup (P : Phases T) (ht : 0 ≤ t) :
    IsLUB (Set.range (sectorNorm P ht)) (⨆ x, sectorNorm P ht x) := by
  have bd : BddAbove (Set.range (sectorNorm P ht)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    apply restrictedNorm (P.source x).axioms ht zero_le_one
    intro v _
    rw [one_mul]
    exact energyContract (P.source x).axioms.w0 v ht
  letI : Nonempty T.Character := ⟨T.selected⟩
  exact isLUB_ciSup bd

theorem supUpper (P : Phases T) (ht : 0 ≤ t) :
    EveryBound P t (⨆ x, sectorNorm P ht x) := by
  intro x v hv
  exact (restrictedUpper (P.source x).axioms ht v hv).trans
    (mul_le_mul_of_nonneg_right ((phaseSup P ht).1 (Set.mem_range_self x)) (sq_nonneg _))

theorem supSelected (P : Phases T) (ht : 0 ≤ t) :
    ‖restrictedHeat (selectedSource P).axioms ht‖ ≤ ⨆ x, sectorNorm P ht x :=
  restrictedNorm _ ht ((norm_nonneg (restrictedHeat (P.source T.selected).axioms ht)).trans ((phaseSup P ht).1 (Set.mem_range_self T.selected)))
    (selectedBound (supUpper P ht))
#print axioms restrictedNorm
#print axioms supSelected
end SpectralTransfer
