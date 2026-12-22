import GridSites
noncomputable section
open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 170000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t B δ : ℝ}
    {U : Set Spacetime} {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {P : Phases T} {ι : Type} {A : ι → PositiveWord C}

def energyForm (Q : WightmanTheory H Λ) (v : H.carrier) (t : ℝ) :=
  ∫ p, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v

def PhaseBound (Q : WightmanTheory H Λ) (t B : ℝ) : Prop :=
  ∀ v : H.carrier, inner ℂ Q.fields.vacuum.1 v = 0 → energyForm Q v t ≤ B*‖v‖^2

def EveryBound (P : Phases T) (t B : ℝ) : Prop :=
  ∀ x, PhaseBound (P.phaseTheory x).2 t B

theorem energyHeat (w0 : Q.W0) (v : H.carrier) (t : ℝ) :
    energyForm Q v t = ∫ p, heat t p ∂Q.energyMomentum.diagonal v := by
  apply integral_congr_ae
  filter_upwards [coneSupport w0 v] with p hp
  have pos : 0 ≤ time p := (norm_nonneg _).trans hp
  simp [heat,max_eq_left pos]

theorem massDiag (E : EnergyMomentumMeasure H) (v : H.carrier) :
    (E.diagonal v).real Set.univ = ‖v‖^2 := by
  have eq := E.diagonalIdentity MeasurableSet.univ v
  rw [E.univ,ContinuousLinearMap.id_apply] at eq
  simpa only [Complex.ofReal_re,show (inner ℂ v v).re = ‖v‖^2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) v] using congrArg Complex.re eq

theorem energyZero (Q : WightmanTheory H Λ) (v : H.carrier) : energyForm Q v 0 = ‖v‖^2 := by
  simp [energyForm,massDiag]

theorem energyContract (w0 : Q.W0) (v : H.carrier) (ht : 0 ≤ t) :
    energyForm Q v t ≤ ‖v‖^2 := by
  rw [energyHeat w0,← massDiag Q.energyMomentum]
  simpa only [integral_const,smul_eq_mul,mul_one] using
    (integral_mono (heatInt (Q.energyMomentum.diagonal v) ht) (integrable_const (1:ℝ))
      (show heat t ≤ fun _ => 1 from fun p => (heatRange ht p).2))

theorem phaseToTable (r : T.Reconstructed) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (A i)) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (bound : EveryBound P t B) : TableBound T D A h t B := by
  let _ := r.normalized
  intro J inst u c
  have f := resolve r (quadraticReading (D := D) (A ∘ u) c hh ht)
  have g := resolve r (quadraticReading (D := D) (A ∘ u) c hh le_rfl)
  rw [← f.2,← g.2,← integral_const_mul]
  apply integral_mono (f.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((g.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
  intro x
  have ok : ∀ i, chronological ((A ∘ u) i) := fun i => hv (u i)
  dsimp only
  rw [packetLaplace (P.source x) ad ok c hh ht, packetZero (P.source x) ad ok c hh]
  exact bound x _ (centeredPacket (P.source x) ok c hh)

theorem tableContract (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (A i)) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    TableBound T D A h t 1 := by
  apply phaseToTable (P := P) r ad hv hh ht
  intro x v _
  rw [one_mul]
  exact energyContract (P.source x).axioms.w0 v ht

theorem tableNonneg (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    {J : Type} [Fintype J] {v : J → PositiveWord C} (hv : ∀ i, chronological (v i))
    (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 ≤ quadratic T D v c h t none := by
  rw [← (resolve r (quadraticReading (D := D) v c hh ht)).2]
  apply integral_nonneg
  intro x
  dsimp only
  rw [packetLaplace (P.source x) ad hv c hh ht]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem tableToPhase (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 < t) (hB : 0 < B)
    (bound : TableBound T D (catalogue ha b U rationalSites (basisTokens r)) h t B) :
    EveryBound P t B := by
  by_cases big : 1 ≤ B
  · intro x v _
    exact (energyContract (P.source x).axioms.w0 v ht.le).trans
      (le_mul_of_one_le_left (sq_nonneg _) big)
  let δ := -Real.log B / t
  have hd : 0 ≤ δ := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hB.le (le_of_not_ge big))) ht.le
  have eq : Real.exp (-δ*t) = B := by
    rw [neg_mul,show δ*t = -Real.log B from div_mul_cancel₀ _ ht.ne',neg_neg,Real.exp_log hB]
  rw [← eq] at bound
  let L := fromWick P ad (catalogue ha b U rationalSites (basisTokens r)) (fun u => u.ordered ha)
  have mix := delayToMixed r L hh ht hd (tableLocal bound)
  intro x v hv
  rw [← eq]
  exact (allSamples r P ad ha hb op hp zero hh mix x v hv t ht.le).2

#print axioms phaseToTable
#print axioms tableToPhase
end SpectralTransfer
