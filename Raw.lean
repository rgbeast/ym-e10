import FiniteWindow
noncomputable section
open MeasureTheory YangMills YangMills.Wilson
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h t δ : ℝ}

/-- The four actual table entries for shifts on different sides. -/
def crossed (T : Hierarchy C) (D : WilsonData R C) (a : PositiveWord C)
    (h u v : ℝ) :=
  term T D a u v 1 none + term T D a (u+h) v (-1) none +
    (term T D a u (v+h) (-1) none + term T D a (u+h) (v+h) 1 none)

theorem mixedPairShift (r : T.Reconstructed) (L : WickData P D A)
    (i : ι) {u v s z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (e : u+v = s+z) (a : ℝ) :
    term T D (A i) u v a none = term T D (A i) s z a none := by
  rw [← (resolve r (termReading T D (A i) hu hv a)).2,
      ← (resolve r (termReading T D (A i) hs hz a)).2]
  apply integral_congr_ae
  filter_upwards with x
  unfold term
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,L.pair x i u v hu hv,
    L.pair x i s z hs hz,e]

theorem mixedCross (r : T.Reconstructed) (L : WickData P D A)
    (i : ι) (hh : 0 ≤ h) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    crossed T D (A i) h u v = curve T D (A i) h none (u+v) := by
  unfold crossed curve difference
  have huv := add_nonneg hu hv
  have huvh := add_nonneg huv hh
  have f := mixedPairShift r L i hu hv le_rfl huv (by ring) 1
  have g := mixedPairShift r L i (add_nonneg hu hh) hv hh huv (by ring) (-1)
  have k := mixedPairShift r L i hu (add_nonneg hv hh) le_rfl huvh (by ring) (-1)
  have j := mixedPairShift r L i (add_nonneg hu hh) (add_nonneg hv hh) hh huvh (by ring) 1
  simp only [Complex.ofReal_one,Complex.ofReal_neg] at f g k j
  rw [f,g,k,j]

def localForm (T : Hierarchy C) (D : WilsonData R C) (a : PositiveWord C)
    (h : ℝ) {J : Type} [Fintype J] (c : J → ℝ) (w : J → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, c i * c j * crossed T D a h (w i) (t+w j)

/-- A dyadic grid in a possibly word-dependent positive-time window.
    No reading on an individual phase occurs in this input. -/
def LocalBound (T : Hierarchy C) (D : WilsonData R C) (A : ι → PositiveWord C)
    (h t δ : ℝ) : Prop :=
  ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ (k : ℕ) (J : Type) [Fintype J] (c : J → ℝ) (s : J → ℕ),
    (∀ j, s j ≤ 2^k) →
    let w (j) := (s j:ℝ)*(d/2^k)
    localForm T D (A i) h c w t ≤ Real.exp (-δ*t)*localForm T D (A i) h c w 0

theorem localToGrid (r : T.Reconstructed) (L : WickData P D A)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (w : LocalBound T D A h t δ) : GridBound T D A h t δ := by
  intro i
  obtain ⟨d,hd,g⟩ := w i
  refine ⟨d,hd,?_⟩
  intro k J inst c s hb
  let shift (j) := (s j:ℝ)*(d/2^k)
  have pos (j) : 0 ≤ shift j := by unfold shift; positivity
  have eq (u) (hu : 0 ≤ u) :
      gridForm c s (d/2^k) (curve T D (A i) h none) u =
        localForm T D (A i) h c shift u := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mixedCross r L i hh (pos a) (add_nonneg hu (pos b))]
    change c a * c b * curve T D (A i) h none (u+shift a+shift b) = _
    rw [add_comm u (shift a),add_assoc]
  rw [eq _ ht,eq _ le_rfl]
  exact g k J c s hb

theorem localTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (ht : 0 < t) (hd : 0 ≤ δ) (w : LocalBound T D A h t δ) :
    SelectedPhaseDecayBound T.theory δ :=
  gridTransfer r L hh ht hd (localToGrid r L.toWickData hh.le ht.le w)
#print axioms localTransfer
end SpectralTransfer
