import Words

noncomputable section
open YangMills YangMills.Wilson
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}

/-- The mixed statement only uses unselected table entries. -/
def MixedDecayBound (T : Hierarchy C) (D : WilsonData R C)
    (A : ι → PositiveWord C) (h δ : ℝ) : Prop :=
  ∀ i, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
    difference T D (A i) h t none ≤ Real.exp (-δ*t)*M

/-- The analytic inputs still to be obtained from the tube boundary.
    The fixed-space condition is stated before using W0 uniqueness.
    Local approximation concerns individual real-time polynomial vectors. -/
structure LocalRealization (P : Reconstruction.Phases T)
    (D : WilsonData R C) (A : ι → PositiveWord C) (h : ℝ) where
  V : ∀ x, ι → (P.phaseTheory x).1.carrier
  U : ∀ x, ℝ → (P.phaseTheory x).1.Operator
  symm : ∀ x t, 0 ≤ t → IsSelfAdjoint (U x t)
  contract : ∀ x t, 0 ≤ t → ∀ v, ‖U x t v‖ ≤ ‖v‖
  zero : ∀ x, U x 0 = 1
  add : ∀ x t s, 0 ≤ t → 0 ≤ s → U x (t+s) = U x t * U x s
  fixed : ∀ x v, U x h v = v → ∀ y,
    (P.phaseTheory x).2.translations.operator y v = v
  gram : ∀ x i s t, 0 ≤ s → 0 ≤ t →
    ObservablePhases.read T (some x) (pairWord D (A i) s t) =
      inner ℂ (U x s (V x i)) (U x t (V x i))
  approx : ∀ x w, ((P.phaseTheory x).2.fields.vector w).1 ∈
    (Submodule.span ℂ (Set.range (V x))).topologicalClosure

variable {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

theorem localTotal (L : LocalRealization P D A h) (x : T.Character) :
    Dense (Submodule.span ℂ (Set.range (L.V x)) : Set (P.phaseTheory x).1.carrier) := by
  have w1 := (P.source x).axioms.w1.domain
  have sub : (P.phaseTheory x).2.fields.domain ≤
      (Submodule.span ℂ (Set.range (L.V x))).topologicalClosure := by
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact L.approx x w
  intro v
  exact closure_minimal (fun _ hx => sub hx) isClosed_closure (w1.denseDomain v)

theorem killFixed (L : LocalRealization P D A h) (x : T.Character)
    (v : (P.phaseTheory x).1.carrier)
    (hv : inner ℂ (P.phaseTheory x).2.fields.vacuum.1 v = 0) :
    v ∈ ((1 - L.U x h).ker)ᗮ := by
  intro u hu
  change (1 - L.U x h) u = 0 at hu
  rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hu
  obtain ⟨z,rfl⟩ := (P.source x).axioms.w0.uniqueVacuum u (L.fixed x u hu.symm)
  rw [inner_smul_left,hv,mul_zero]

theorem gramDifference (L : LocalRealization P D A h) (hh : 0 ≤ h)
    (x : T.Character) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    difference T D (A i) h (t+t) (some x) =
      ‖L.U x t ((1 - L.U x h) (L.V x i))‖^2 := by
  have ht' := add_nonneg ht ht
  have eq : ContinuousLinearMap.adjoint (L.U x t) = L.U x t := L.symm x t ht
  have mid (v : (P.phaseTheory x).1.carrier) :
      ‖L.U x t v‖^2 = (inner ℂ v (L.U x (t+t) v)).re := by
    rw [L.add x t t ht ht, mul_apply_eq_comp]
    have e := ContinuousLinearMap.adjoint_inner_left (L.U x t) (L.U x t v) v
    rw [eq] at e
    rw [← e]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [mid, sub_apply, one_apply_eq_self, map_sub]
  unfold difference term
  rw [L.gram x i 0 _ le_rfl ht', L.gram x i h _ hh ht',
    L.gram x i 0 _ le_rfl (add_nonneg ht' hh), L.gram x i h _ hh (add_nonneg ht' hh),
    L.zero, L.add x _ h ht' hh, mul_apply_eq_comp, one_apply_eq_self]
  simp only [inner_sub_left,inner_sub_right,one_mul,neg_mul,Complex.neg_re,Complex.sub_re]
  ring

theorem powers (L : LocalRealization P D A h) (x : T.Character)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (L.U x t)^n = L.U x (n*t) := by
  induction n with
  | zero => simp [L.zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, L.add x _ t (by positivity) ht]

theorem selectedDecay (r : T.Reconstructed) (L : LocalRealization P D A h)
    (hh : 0 ≤ h) (m : MixedDecayBound T D A h δ)
    (t : ℝ) (ht : 0 ≤ t) (v : (P.phaseTheory T.selected).1.carrier)
    (hv : inner ℂ (P.phaseTheory T.selected).2.fields.vacuum.1 v = 0) :
    0 ≤ (inner ℂ v (L.U T.selected t v)).re ∧
    (inner ℂ v (L.U T.selected t v)).re ≤ Real.exp (-δ*t)*‖v‖^2 := by
  let s := t/2
  have hs : 0 ≤ s := div_nonneg ht (by norm_num)
  have split : s+s=t := add_halves _
  let x := T.selected
  have mid : (inner ℂ v (L.U x t v)).re = ‖L.U x s v‖^2 := by
    have e := ContinuousLinearMap.adjoint_inner_left (L.U x s) (L.U x s v) v
    have eq : ContinuousLinearMap.adjoint (L.U x s) = L.U x s := L.symm x s hs
    rw [eq] at e
    rw [← split, L.add x s s hs hs, mul_apply_eq_comp, ← e]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [mid]
  refine ⟨sq_nonneg _, onComplement (L.symm x s hs)
    (IsSelfAdjoint.sub (IsSelfAdjoint.one _) (L.symm x h hh)) (Real.exp_pos _).le
    (L.V x) (localTotal L x) ?_ v (killFixed L x v hv)⟩
  intro i
  refine generatorRate r P (fun y => L.U y s) (fun y => L.symm y s hs)
    (fun y => L.contract y s hs) (fun y => (1 - L.U y h) (L.V y i))
    (fun n => difference T D (A i) h (n*t)) (fun n => differenceReading _ _ _ hh
      (by positivity)) ?_ (Real.exp_pos _).le ?_
  · intro n y
    rw [powers L y s hs, show (n:ℝ)*t = n*s+n*s by rw [← mul_add,split]]
    exact gramDifference L hh y i _ (by positivity)
  · obtain ⟨M,hM⟩ := m i
    refine ⟨M,fun n => ?_⟩
    rw [← Real.exp_nat_mul,show (n:ℝ)*(-δ*t) = -δ*(n*t) by ring]
    exact hM _ (by positivity)
#print axioms selectedDecay
end SpectralTransfer
