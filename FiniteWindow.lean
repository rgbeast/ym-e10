import Normalized

noncomputable section
open MeasureTheory YangMills YangMills.Wilson
namespace SpectralTransfer

/-- Every filter is a finite signed word combination on the indicated grid. -/
theorem packetCoefficients (r δ : ℝ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (s : J → ℕ),
      (∀ i, s i ≤ 2^k) ∧ ∀ (F : ℝ → ℝ) (u : ℝ),
        packet r δ k F u = ∑ i, c i * F (u + (s i:ℝ)*r) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => Real.exp (r*δ),fun _ => 1,fun i => by simp,?_⟩
    intro F u
    simp [packet]
  | succ k ih =>
    obtain ⟨J,inst,c,s,hb,he⟩ := ih
    let _ := inst
    refine ⟨(J × J) ⊕ Unit,inferInstance,Sum.elim
      (fun p => 2*c p.1*c p.2) (fun _ => -1),
      Sum.elim (fun p => s p.1+s p.2) (fun _ => 0),?_,?_⟩
    · rintro (⟨i,j⟩|_)
      · simp only [Sum.elim_inl,pow_succ,Nat.mul_two]
        exact Nat.add_le_add (hb i) (hb j)
      · exact Nat.zero_le _
    · intro F u
      rw [packet,he,Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Nat.cast_zero,
        zero_mul,add_zero,neg_one_mul,sub_eq_add_neg]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [he,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_add,add_mul,← add_assoc]
      ring

def gridForm {J : Type} [Fintype J] (c : J → ℝ) (s : J → ℕ) (r : ℝ)
    (F : ℝ → ℝ) (u : ℝ) :=
  ∑ i, ∑ j, c i * c j * F (u + (s i:ℝ)*r + (s j:ℝ)*r)

theorem testedGrid (r δ : ℝ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (s : J → ℕ),
      (∀ i, s i ≤ 2^k) ∧ ∀ (F : ℝ → ℝ) (u : ℝ),
        tested r δ k F u = gridForm c s r F u := by
  obtain ⟨J,inst,c,s,hb,he⟩ := packetCoefficients r δ k
  let _ := inst
  refine ⟨J,inst,c,s,hb,?_⟩
  intro F u
  unfold tested gridForm
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
#print axioms testedGrid

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h t δ : ℝ}

def GridBound (T : Hierarchy C) (D : WilsonData R C)
    (A : ι → PositiveWord C) (h t δ : ℝ) : Prop :=
  ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ (k : ℕ) (J : Type) [Fintype J] (c : J → ℝ) (s : J → ℕ),
    (∀ j, s j ≤ 2^k) →
    gridForm c s (d/2^k) (curve T D (A i) h none) t ≤
      Real.exp (-δ*t)*gridForm c s (d/2^k) (curve T D (A i) h none) 0

theorem gridWindow (w : GridBound T D A h t δ) : WindowBound T D A h t δ := by
  intro i
  obtain ⟨d,hd,g⟩ := w i
  refine ⟨d,hd,fun k => ?_⟩
  obtain ⟨J,inst,c,s,hb,he⟩ := testedGrid (d/2^k) δ k
  let _ := inst
  rw [he,he]
  exact g k J c s hb

theorem gridTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (ht : 0 < t) (hd : 0 ≤ δ) (w : GridBound T D A h t δ) :
    SelectedPhaseDecayBound T.theory δ :=
  windowTransfer r L hh ht hd (gridWindow w)
#print axioms gridTransfer
end SpectralTransfer
