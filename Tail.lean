import Physical

noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

def MixedTail (T : Hierarchy C) (D : WilsonData R C)
    (A : ι → PositiveWord C) (h δ : ℝ) : Prop :=
  ∀ i, ∃ M : ℝ, ∀ᶠ t : ℝ in atTop,
    difference T D (A i) h t none ≤ Real.exp (-δ*t)*M

theorem mixedContract (r : T.Reconstructed) (L : WickData P D A) (hh : 0 ≤ h)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ difference T D (A i) h t none ∧
    difference T D (A i) h t none ≤ difference T D (A i) h 0 none := by
  let _ := r.normalized
  have a := resolve r (differenceReading T D (A i) hh ht)
  have b := resolve r (differenceReading T D (A i) hh le_rfl)
  rw [← a.2,← b.2]
  constructor
  · apply integral_nonneg
    intro x
    dsimp only [Pi.zero_apply]
    rw [laplaceDifference L hh i x ht]
    exact integral_nonneg fun p => mul_nonneg (heatRange ht p).1 (sq_nonneg _)
  · apply integral_mono (a.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (b.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro x
    dsimp only [Pi.zero_apply]
    rw [laplaceDifference L hh i x ht,laplaceDifference L hh i x le_rfl]
    apply integral_mono (kernelInt _ hh ht) (kernelInt _ hh le_rfl)
    intro p
    exact mul_le_mul_of_nonneg_right
      (show heat t p ≤ heat 0 p by simpa [heat] using (heatRange ht p).2) (sq_nonneg _)

theorem fromTail (r : T.Reconstructed) (L : WickData P D A) (hh : 0 ≤ h)
    (hd : 0 ≤ δ) (m : MixedTail T D A h δ) : MixedDecayBound T D A h δ := by
  intro i
  obtain ⟨M,hM⟩ := m i
  obtain ⟨s,hs⟩ := eventually_atTop.1 hM
  let c := difference T D (A i) h 0 none
  refine ⟨max M (c / Real.exp (-δ*s)), fun t ht => ?_⟩
  by_cases hts : s ≤ t
  · exact (hs t hts).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  · have he : Real.exp (-δ*s) ≤ Real.exp (-δ*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hts) (neg_nonpos.mpr hd))
    have hc : 0 ≤ c := (mixedContract r L hh i le_rfl).1
    refine (mixedContract r L hh i ht).2.trans ?_
    calc
      c = Real.exp (-δ*s) * (c / Real.exp (-δ*s)) := by
        rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
      _ ≤ _ := mul_le_mul he (le_max_right _ _) (div_nonneg hc (Real.exp_pos _).le)
        (Real.exp_pos _).le

theorem tailTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (hd : 0 < δ) (m : MixedTail T D A h δ) : SelectedPhaseDecayBound T.theory δ :=
  physicalTransfer r L hh (fromTail r L.toWickData hh.le hd.le m)
#print axioms tailTransfer
end SpectralTransfer
