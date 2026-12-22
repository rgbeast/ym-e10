import Packet
noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h t δ : ℝ}

def curve (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    (h : ℝ) (x : Option T.Character) (u : ℝ) := difference T D A h u x

/-- Only one time t is tested. The window d may depend on the word.
    The tested pairing is a finite combination of unselected table entries. -/
def WindowBound (T : Hierarchy C) (D : WilsonData R C)
    (A : ι → PositiveWord C) (h t δ : ℝ) : Prop :=
  ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ k : ℕ,
    tested (d/2^k) δ k (curve T D (A i) h none) t ≤
      Real.exp (-δ*t)*tested (d/2^k) δ k (curve T D (A i) h none) 0

theorem mixedStep (r : T.Reconstructed) (L : WickData P D A) (hh : 0 < h)
    (ht : 0 < t) (hd : 0 ≤ δ) (w : WindowBound T D A h t δ)
    (i : ι) (u : ℝ) (hu : 0 ≤ u) :
    curve T D (A i) h none (t+u) ≤ Real.exp (-δ*t)*curve T D (A i) h none u := by
  let _ := r.normalized
  let F := curve T D (A i) h
  let b := Real.exp (-δ*t)
  have fr : ∀ s, 0 ≤ s → Reading T (fun x => F x s) :=
    fun s hs => differenceReading T D (A i) hh.le hs
  obtain ⟨d,hp,bound⟩ := w i
  by_contra! fail
  let z := F none (t+u) - b * F none u
  have hz : 0 < z := sub_pos.mpr fail
  obtain ⟨c,hc'⟩ := exists_gt (max 0 (2*F none 0 / z))
  have hc := (le_max_left _ _).trans_lt hc'
  have high := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hc')
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (c^2*t/d) (by norm_num : (1:ℝ) < 2)
  have big := ((div_lt_iff₀ hp).mp hk).le
  let B (x) := tested (d/2^k) δ k (F x)
  have br : ∀ s, 0 ≤ s → Reading T (fun x => B x s) :=
    testedReading (by positivity) δ k fr
  let loss (x) := c*(F x (t+u) - b*F x u) - (B x t - b*B x 0 + 2*F x 0)
  have lr : Reading T loss := by
    have neg {f g : Option T.Character → ℝ} (rf : Reading T f) (rg : Reading T g) :
        Reading T (fun x => f x - g x) := by
      simpa only [neg_one_mul,sub_eq_add_neg] using Reading.add rf (scaleReading (-1) rg)
    exact neg (scaleReading c (neg (fr _ (add_nonneg ht.le hu)) (scaleReading b (fr u hu))))
      (.add (neg (br t ht.le) (scaleReading b (br 0 le_rfl))) (scaleReading 2 (fr 0 le_rfl)))
  have nonpos : loss none ≤ 0 := by
    rw [← (resolve r lr).2]
    apply integral_nonpos
    intro x
    change loss (some x) ≤ 0
    apply sub_nonpos.mpr
    have mf : Moment (diagonal P x (L.V x i)) (F (some x)) (weight h) :=
      fun s hs => ⟨kernelInt _ hh.le hs,laplaceDifference L hh.le i x hs⟩
    exact integratedPacket ht hu hp hd hc k big mf (fun _ => sq_nonneg _)
  have wt : B none t ≤ b * B none 0 := bound k
  change c*z - (B none t - b*B none 0 + 2*F none 0) ≤ 0 at nonpos
  linarith

theorem iterateWindow {F : ℝ → ℝ} (ht : 0 < t) (hd : 0 ≤ δ)
    (basic : ∀ u : ℝ, 0 ≤ u → 0 ≤ F u ∧ F u ≤ F 0)
    (step : ∀ u, 0 ≤ u → F (t+u) ≤ Real.exp (-δ*t)*F u) :
    ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → F u ≤ Real.exp (-δ*u)*M := by
  let M := Real.exp (δ*t)*F 0
  have base (u : ℝ) (hu : 0 ≤ u) (le : u ≤ t) : F u ≤ Real.exp (-δ*u)*M := by
    unfold M
    rw [← mul_assoc,← Real.exp_add]
    exact (basic u hu).2.trans (le_mul_of_one_le_left (basic _ le_rfl).1
      (Real.one_le_exp_iff.mpr (by nlinarith)))
  have aux (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (le : u ≤ n*t) : F u ≤ Real.exp (-δ*u)*M := by
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at le
      exact base u hu (le.trans ht.le)
    | succ n ih =>
      by_cases hle : u ≤ t
      · exact base u hu hle
      rw [Nat.cast_succ,add_mul,one_mul] at le
      have hn : 0 ≤ u-t := by linarith
      have e := (step _ hn).trans (mul_le_mul_of_nonneg_left
        (ih _ hn (by linarith)) (Real.exp_pos _).le)
      rw [show t + (u-t) = u by ring,← mul_assoc,← Real.exp_add,
        show -δ*t + -δ*(u-t) = -δ*u by ring] at e
      exact e
  refine ⟨M,fun u hu => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (u/t)
  exact aux n u hu ((div_lt_iff₀ ht).mp hn).le

theorem windowTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (ht : 0 < t) (hd : 0 ≤ δ) (w : WindowBound T D A h t δ) :
    SelectedPhaseDecayBound T.theory δ := by
  apply physicalTransfer r L hh
  intro i
  exact iterateWindow (F := curve T D (A i) h none) ht hd
    (fun _ hu => mixedContract r L.toWickData hh.le i hu) (mixedStep r L.toWickData hh ht hd w i)
#print axioms windowTransfer
end SpectralTransfer
