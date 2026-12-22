import Orbit
import Tail
noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {ι : Type}

/-- Permitted steps from the local sharp vectors in the analytic proof.
    Analytic continuation can be iterated along different complex lines.
    No assumption about a closed span occurs in these rules. -/
inductive Generated (V : ι → H.carrier) : H.carrier → Prop where
  | word (i : ι) : Generated V (V i)
  | zero : Generated V 0
  | add {x y} : Generated V x → Generated V y → Generated V (x+y)
  | scale (c : ℂ) {x} : Generated V x → Generated V (c • x)
  | limit (u : ℕ → H.carrier) (x : H.carrier) :
      (∀ n, Generated V (u n)) → Tendsto u atTop (𝓝 x) → Generated V x
  | smear {α : Type} [MeasurableSpace α] (μ : Measure α) (u : α → H.carrier) :
      (∀ a, Generated V (u a)) → Integrable u μ → Generated V (∫ a, u a ∂μ)
  | line (u : ℂ → H.carrier) (D : Set ℂ) (a b : ℂ) (z : ℕ → ℂ) :
      IsPreconnected D → a ∈ D → b ∈ D →
      (∀ w : H.carrier, AnalyticOnNhd ℂ (fun t => inner ℂ w (u t)) D) →
      Tendsto z atTop (𝓝[≠] a) →
      (∀ n, Generated V (u (z n))) → Generated V (u b)

theorem annihilate {V : ι → H.carrier} {w : H.carrier}
    (hw : w ∈ (Submodule.span ℂ (Set.range V))ᗮ)
    {v : H.carrier} (hv : Generated V v) : inner ℂ w v = 0 := by
  induction hv with
  | word i =>
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self i)) hw
  | zero => exact inner_zero_right _
  | add _ _ hu hv => rw [inner_add_right,hu,hv,add_zero]
  | scale c _ hu => rw [inner_smul_right,hu,mul_zero]
  | limit u x _ h ih =>
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) h)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ih n).symm))
  | smear μ u _ hi ih =>
    change (innerSL ℂ w) (∫ a, u a ∂μ) = 0
    rw [← (innerSL ℂ w).integral_comp_comm hi]
    change (∫ a, inner ℂ w (u a) ∂μ) = 0
    simp [ih]
  | line u D a b z conn ha hb han hz _ ih =>
    have eq : Set.EqOn (fun t => inner ℂ w (u t)) (fun _ => (0:ℂ)) D := by
      apply (han w).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const conn ha
      exact hz.frequently (Frequently.of_forall ih)
    exact eq hb

/-- Two scalar limits of regularized vectors suffice for the W1 boundary. -/
theorem scalarBoundary {V : ι → H.carrier} {v : H.carrier} {u : ℕ → H.carrier}
    (hg : ∀ n, Generated V (u n))
    (diag : Tendsto (fun n => (inner ℂ (u n) (u n)).re) atTop (𝓝 (‖v‖^2)))
    (cross : Tendsto (fun n => (inner ℂ (u n) v).re) atTop (𝓝 (‖v‖^2))) :
    v ∈ (Submodule.span ℂ (Set.range V)).topologicalClosure := by
  have sq (y : H.carrier) : (inner ℂ y y).re = ‖y‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) y
  have lim : Tendsto (fun n => ‖u n - v‖^2) atTop (𝓝 0) := by
    have e := (diag.sub (cross.const_mul 2)).add_const (‖v‖^2)
    rw [show ‖v‖^2 - 2*‖v‖^2 + ‖v‖^2 = 0 by ring] at e
    refine e.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [norm_sub_sq (𝕜 := ℂ),sq]
    rfl
  have hl : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using lim.sqrt
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  exact annihilate hw (.limit u v hg hl)
#print axioms scalarBoundary

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {A : ι → PositiveWord C}
    {P : Reconstruction.Phases T} {h t δ : ℝ}

/-- Remaining analytic data. These express the contour-shift construction,
    the action of real translations and the scalar boundary limits. -/
structure TubeInput (P : Reconstruction.Phases T)
    (D : WilsonData R C) (A : ι → PositiveWord C) where
  V : ∀ x, ι → (P.phaseTheory x).1.carrier
  orbit : ∀ x i, Orbit (P.phaseTheory x).2 (V x i)
  wick : ∀ x i s t, 0 ≤ s → 0 ≤ t →
    (ObservablePhases.read T (some x) (pairWord D (A i) s t)).re =
      (inner ℂ (V x i) ((orbit x i).V (-(s+t):ℝ))).re
  boundary : ∀ x w, let v := ((P.phaseTheory x).2.fields.vector w).1
    ∃ u : ℕ → (P.phaseTheory x).1.carrier, (∀ n, Generated (V x) (u n)) ∧
    Tendsto (fun n => (inner ℂ (u n) (u n)).re) atTop (𝓝 (‖v‖^2)) ∧
    Tendsto (fun n => (inner ℂ (u n) v).re) atTop (𝓝 (‖v‖^2))

def TubeInput.laplace (a : TubeInput P D A) : LaplaceData P D A where
  V := a.V
  pair x i s t hs ht := (a.wick x i s t hs ht).trans
    (orbitLaplace (P.source x).axioms.w0 (a.orbit x i) (add_nonneg hs ht))
  approx x w := by
    obtain ⟨_,hg,diag,cross⟩ := a.boundary x w
    exact scalarBoundary hg diag cross

theorem tubeTransfer (r : T.Reconstructed) (a : TubeInput P D A) (hh : 0 < h)
    (hd : 0 < δ) (m : MixedTail T D A h δ) : SelectedPhaseDecayBound T.theory δ :=
  tailTransfer r a.laplace hh hd m
#print axioms tubeTransfer
end SpectralTransfer
