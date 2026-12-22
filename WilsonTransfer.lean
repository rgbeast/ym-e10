module
public import Dyadic
public import YangMills.VacuumReconstruction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory YangMills Filter Topology
namespace SpectralTransfer
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- Real linear combinations of the real and imaginary parts of separated table entries. -/
inductive Reading (T : Hierarchy C) : (Option T.Character → ℝ) → Prop where
 | atom {n : ℕ} (a : Fin n → T.Tag) (x : Points n)
     (hx : x ∈ WilsonFamily.separated n) (z : ℂ) :
     Reading T (fun s => (z * T.correlation s a x).re)
 | add {u v} : Reading T u → Reading T v → Reading T (fun s => u s + v s)

theorem resolve (h : T.Reconstructed) {u : Option T.Character → ℝ} (r : Reading T u) :
    Continuous (fun i => u (some i)) ∧ (∫ i, u (some i) ∂T.phaseMeasure) = u none := by
  let _ := h.normalized
  induction r with
  | atom a x hx z =>
    have hc : Continuous (fun i => z * T.correlation (some i) a x) :=
      continuous_const.mul (h.characterContinuity a x hx)
    refine ⟨Complex.continuous_re.comp hc, ?_⟩
    have hi := hc.integrable_of_hasCompactSupport
      (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
    exact (integral_re hi).trans (congrArg Complex.re
      ((integral_const_mul z _).trans (congrArg (z * ·) (h.mixture a x hx))))
  | add _ _ ih jh =>
    refine ⟨ih.1.add jh.1, ?_⟩
    rw [integral_add (ih.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (jh.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ih.2, jh.2]

/-- Positivity, contractivity, Cauchy-Schwarz and the mixed bound are explicit
inputs. Continuity, integrability, disintegration and full support are derived. -/
theorem wilsonTransfer (h : T.Reconstructed) (F : ℕ → Option T.Character → ℝ)
    (r : ∀ n, Reading T (F n))
    (pos : ∀ n x, 0 ≤ F n (some x)) (dec : ∀ x, F 1 (some x) ≤ F 0 (some x))
    (cs : ∀ n x, F n (some x) ^ 2 ≤ F 0 (some x) * F (n+n) (some x))
    {a : ℝ} (ha : 0 ≤ a)
    (mixed : ∀ b : ℝ, a < b → ∀ c : ℝ, 0 < c →
      ∃ k : ℕ, F (2^k) none < b ^ (2^k : ℕ) * c) :
    F 1 (some T.selected) ≤ a * F 0 (some T.selected) := by
  let _ := h.normalized
  let _ := h.fullSupport
  refine transfer T.phaseMeasure (fun n x => F n (some x)) (fun n => (resolve h (r n)).1)
    pos dec cs ha ?_ T.selected
  intro b hb c hc
  obtain ⟨k,hk⟩ := mixed b hb c hc
  exact ⟨k, (resolve h (r (2^k))).2.trans_lt hk⟩


lemma momentCS {H : HilbertSpace} (S : H.Operator) (hs : IsSelfAdjoint S)
    (v : H.carrier) (n : ℕ) :
    (‖(S^n) v‖ ^ 2)^2 ≤ ‖v‖^2 * ‖(S^(n+n)) v‖^2 := by
  have he : ContinuousLinearMap.adjoint (S^n) = S^n := hs.pow n
  have aux := ContinuousLinearMap.adjoint_inner_left (S^n) ((S^n) v) v
  rw [he] at aux
  have hm := norm_inner_le_norm (𝕜 := ℂ) v ((S^n) ((S^n) v))
  rw [← aux, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hm
  rw [pow_add, mul_apply_eq_comp, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hm 2

lemma dyadicSmall {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (bound : ∃ M : ℝ, ∀ k : ℕ, f (2^k) ≤ a^(2^k : ℕ) * M)
    (b : ℝ) (hb : a < b) (c : ℝ) (hc : 0 < c) :
    ∃ k : ℕ, f (2^k) < b^(2^k : ℕ) * c := by
  obtain ⟨M, hM⟩ := bound
  have bp := ha.trans_lt hb
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha bp.le)
    ((div_lt_one bp).mpr hb)).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have lim : Tendsto (fun k : ℕ => (a/b)^(2^k : ℕ) * M) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h.mul_const M
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hc)).exists
  change (a/b)^(2^k : ℕ) * M < c at hk
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos bp _), mul_comm c] at hk
  exact ⟨k,(hM k).trans_lt hk⟩

/-- S is the physical half-step. The correspondence with the table and the
mixed estimates are inputs. The closure may be the whole vacuum complement. -/
theorem wilsonClosure (h : T.Reconstructed) (P : Reconstruction.Phases T)
    (S : ∀ x, (P.phaseTheory x).1.Operator)
    (hs : ∀ x, IsSelfAdjoint (S x)) (hc : ∀ x v, ‖S x v‖ ≤ ‖v‖)
    {ι : Type*} (V : ∀ x, ι → (P.phaseTheory x).1.carrier)
    (F : ι → ℕ → Option T.Character → ℝ)
    (read : ∀ i n, Reading T (F i n))
    (gram : ∀ i n x, F i n (some x) = ‖((S x)^n) (V x i)‖ ^ 2)
    {a : ℝ} (ha : 0 ≤ a)
    (mixed : ∀ i, ∃ M : ℝ, ∀ k : ℕ, F i (2^k) none ≤ a^(2^k : ℕ) * M)
    (v : (P.phaseTheory T.selected).1.carrier)
    (hv : v ∈ closure (Set.range (V T.selected))) :
    ‖S T.selected v‖ ^ 2 ≤ a * ‖v‖ ^ 2 := by
  have step (i : ι) : F i 1 (some T.selected) ≤ a * F i 0 (some T.selected) := by
    refine wilsonTransfer h (F i) (read i) ?_ ?_ ?_ ha (dyadicSmall (f := fun n => F i n none) ha (mixed i))
    · intro n x
      rw [gram]
      exact sq_nonneg _
    · intro x
      rw [gram, gram, pow_one, pow_zero, one_apply_eq_self]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc _ _) _
    · intro n x
      rw [gram, gram, gram, pow_zero, one_apply_eq_self]
      exact momentCS (S x) (hs x) (V x i) n
  have closed : IsClosed {w | ‖S T.selected w‖ ^ 2 ≤ a * ‖w‖ ^ 2} :=
    isClosed_le ((S T.selected).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))
  refine closure_minimal ?_ closed hv
  rintro _ ⟨i, rfl⟩
  have hi := step i
  rw [gram, gram, pow_one, pow_zero, one_apply_eq_self] at hi
  exact hi

#print axioms wilsonClosure
end SpectralTransfer
