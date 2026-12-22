import Basis
import Raw
import Tail
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Phases T} {A : ι → PositiveWord C} {h t δ a b : ℝ} {U : Set Spacetime}

theorem delayToMixed (r : T.Reconstructed) (L : WickData P D A)
    (hh : 0 < h) (ht : 0 < t) (hd : 0 ≤ δ) (w : LocalBound T D A h t δ) :
    MixedDecayBound T D A h δ := by
  intro i
  exact iterateWindow (F := curve T D (A i) h none) ht hd
    (fun _ hu => mixedContract r L hh.le i hu)
    (mixedStep r L hh ht hd (gridWindow (localToGrid r L hh.le ht.le w)) i)

theorem allSamples (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U)
    (zero : time p = 0) (hh : 0 < h)
    (mix : MixedDecayBound T D (catalogue ha b U rationalSites (basisTokens r)) h δ)
    (x : T.Character) : SelectedPhaseDecayBound (P.phaseTheory x).2 δ := by
  let L := fromWick P ad (catalogue ha b U rationalSites (basisTokens r)) (fun u => u.ordered ha)
  apply samplePhase (P.source x) r ad ha hb op hp zero rationalDense (tokenSpan r)
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L hh mix v x)

theorem kernelRate (hh : 0 ≤ h) (ht : 0 ≤ t) (p : Spacetime) :
    (1+t)^2 * kernel h t p ≤ (1+2*h)^2 := by
  let E := max (time p) 0
  have he : 0 ≤ E := le_max_right _ _
  have hw : 1 - heat h p ≤ h * E := by
    unfold heat
    change 1 - Real.exp (-h*E) ≤ _
    linarith [Real.add_one_le_exp (-h*E)]
  have ht' : 0 ≤ t/2 := by positivity
  have u := heatRange ht' p
  have v := heatRange hh p
  have key : t * E * heat (t/2) p ≤ 2 := by
    change t * E * Real.exp (-(t/2)*E) ≤ 2
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (t/2*E)]
  have aux : (1+t)* (heat (t/2) p * (1-heat h p)) ≤ 1+2*h := by
    rw [add_mul,one_mul]
    apply add_le_add (mul_le_one₀ u.2 (sub_nonneg.mpr v.2) (sub_le_self _ v.1))
    calc
      _ ≤ t*(heat (t/2) p*(h*E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw u.1) ht
      _ = t*E*heat (t/2) p*h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right key hh
  have eq : heat t p = heat (t/2) p ^ 2 := by
    rw [sq,← heatAdd,add_halves]
  unfold kernel weight
  rw [eq,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg u.1 (sub_nonneg.mpr v.2))) aux _

theorem phaseRate (L : WickData P D A) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (i : ι) (x : T.Character) :
    (1+t)^2 * difference T D (A i) h t (some x) ≤
      (1+2*h)^2 * term T D (A i) 0 0 1 (some x) := by
  unfold term
  rw [one_mul,L.pair x i 0 0 le_rfl le_rfl,zero_add,laplaceDifference L hh i x ht,
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono ((kernelInt _ hh ht).const_mul _) ((heatInt _ le_rfl).const_mul _)
  intro p
  simpa only [heat,neg_zero,zero_mul,Real.exp_zero,mul_one] using kernelRate hh ht p

theorem mixedRate (r : T.Reconstructed) (L : WickData P D A) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (i : ι) :
    (1+t)^2 * difference T D (A i) h t none ≤ (1+2*h)^2 * term T D (A i) 0 0 1 none := by
  let _ := r.normalized
  have f := resolve r (differenceReading T D (A i) hh ht)
  have g := resolve r (termReading T D (A i) le_rfl le_rfl 1)
  rw [← f.2,← g.2,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((f.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    ((g.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    (phaseRate L hh ht i)
#print axioms allSamples
#print axioms delayToMixed
#print axioms phaseRate
#print axioms mixedRate
end SpectralTransfer
