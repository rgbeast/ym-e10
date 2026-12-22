import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMills.Existence
import YangMills.PerturbativeMatching
import YangMills.Phases
import YangMills.VacuumReconstruction
-- Dyadic.lean
noncomputable section








/- A scalar transfer lemma for time differences on compact phase spaces. -/

open MeasureTheory Filter Topology

namespace SpectralTransfer

lemma amplify (F : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b) (h0 : 0 < F 0)
    (h1 : b * F 0 ≤ F 1) (cs : ∀ n, F n ^ 2 ≤ F 0 * F (n+n)) (k : ℕ) :
    b ^ (2^k : ℕ) * F 0 ≤ F (2^k) := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, pow_add]
    apply le_of_mul_le_mul_left _ h0
    calc
      _ = (b ^ (2^k : ℕ) * F 0)^2 := by ring
      _ ≤ F (2^k)^2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ _ := cs _

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A violation at any character forces a strictly positive, common prefactor at
every dyadic time. No measure lower bound for an individual character is used. -/
theorem obstruction (F : ℕ → X → ℝ) (cont : ∀ n, Continuous (F n))
    (pos : ∀ n x, 0 ≤ F n x) (dec : ∀ x, F 1 x ≤ F 0 x)
    (cs : ∀ n x, F n x ^ 2 ≤ F 0 x * F (n+n) x)
    {b : ℝ} (hb : 0 ≤ b) {x : X} (bad : b * F 0 x < F 1 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, b ^ (2^k : ℕ) * c ≤ ∫ y, F (2^k) y ∂μ := by
  let g : X → ℝ := fun y => max (F 1 y - b * F 0 y) 0
  have gc : Continuous g := ((cont 1).sub (continuous_const.mul (cont 0))).max continuous_const
  have gi : Integrable g μ := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gp : 0 ≤ g := fun y => le_max_right _ _
  have gx : 0 < g x := lt_of_lt_of_le (sub_pos.mpr bad) (le_max_left _ _)
  refine ⟨∫ y, g y ∂μ, integral_pos_of_integrable_nonneg_nonzero gc gi gp gx.ne', ?_⟩
  intro k
  rw [← integral_const_mul]
  apply integral_mono (gi.const_mul _) ((cont _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  intro y
  change b ^ (2^k : ℕ) * max (F 1 y - b * F 0 y) 0 ≤ F (2^k) y
  by_cases h : b * F 0 y < F 1 y
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    have p := mul_nonneg hb (pos 0 y)
    have h0 := lt_of_lt_of_le (lt_of_le_of_lt p h) (dec y)
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ p) (dec y))
      (pow_nonneg hb _)) (amplify (fun n => F n y) b hb h0 h.le (fun n => cs n y) k)
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
    exact pos _ _

theorem transfer (F : ℕ → X → ℝ) (cont : ∀ n, Continuous (F n))
    (pos : ∀ n x, 0 ≤ F n x) (dec : ∀ x, F 1 x ≤ F 0 x)
    (cs : ∀ n x, F n x ^ 2 ≤ F 0 x * F (n+n) x)
    {a : ℝ} (ha : 0 ≤ a)
    (mixed : ∀ b : ℝ, a < b → ∀ c : ℝ, 0 < c →
      ∃ k : ℕ, (∫ y, F (2^k) y ∂μ) < b ^ (2^k : ℕ) * c) :
    ∀ x, F 1 x ≤ a * F 0 x := by
  intro x
  by_contra! h
  have h0 := lt_of_lt_of_le (lt_of_le_of_lt (mul_nonneg ha (pos 0 x)) h) (dec x)
  obtain ⟨b, hb, hbx⟩ := exists_between ((lt_div_iff₀ h0).mpr h)
  obtain ⟨c, hc, lower⟩ := obstruction μ F cont pos dec cs (ha.trans hb.le)
    ((lt_div_iff₀ h0).mp hbx)
  obtain ⟨k, hk⟩ := mixed b hb c hc
  exact (lower k).not_gt hk

#print axioms transfer
end SpectralTransfer

end

-- WilsonTransfer.lean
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

end

-- Quarter.lean
noncomputable section







/- Three-time estimates on the realification of the mixed Hilbert space. -/


namespace SpectralTransfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Approx (T : E →L[ℝ] E) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : E, ‖v‖ = 1 ∧ ‖T v - y • v‖ < ε

theorem quarterIdentity (T : E →L[ℝ] E) (v : E) :
    ‖T v - (1/2 : ℝ) • v‖^2 =
    ‖v‖^2 / 4 - (inner ℝ (T v) v - ‖T v‖^2) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

theorem residual (T : E →L[ℝ] E) {c : ℝ}
    (D : Set E) (hd : Dense D)
    (bound : ∀ v ∈ D, inner ℝ (T v) v - ‖T v‖ ^ 2 ≤ c * (1-c) * ‖v‖ ^ 2) :
    ∀ v, (1/2 - c) * ‖v‖ ≤ ‖T v - (1/2 : ℝ) • v‖ := by
  have closed : IsClosed {v : E | (1/2 - c) * ‖v‖ ≤ ‖T v - (1/2 : ℝ) • v‖} :=
    isClosed_le (continuous_const.mul continuous_norm)
      ((T.continuous.sub (continuous_const.smul continuous_id)).norm)
  intro v
  refine closure_minimal ?_ closed (hd v)
  intro u hu
  change (1/2 - c) * ‖u‖ ≤ ‖T u - (1/2 : ℝ) • u‖
  have h : ((1/2 - c) * ‖u‖)^2 ≤ ‖T u - (1/2 : ℝ) • u‖^2 := by
    rw [quarterIdentity]
    linarith [bound u hu]
  nlinarith [norm_nonneg (T u - (1/2 : ℝ) • u)]

/-- The physical downward interval is an input, derived on paper from boosts.
The matrix inequality needs only a dense set, with no common Gram lower bound. -/
theorem quarterTransfer (T : E →L[ℝ] E) {q c : ℝ} (hc : c < 1/2)
    (interval : ∀ y : ℝ, 0 < y → y ≤ q → Approx T y)
    (D : Set E) (hd : Dense D)
    (bound : ∀ v ∈ D, inner ℝ (T v) v - ‖T v‖ ^ 2 ≤ c * (1-c) * ‖v‖ ^ 2)
    (h0 : 0 ≤ c) : q ≤ c := by
  by_contra! h
  let y := min q (1/2 : ℝ)
  have hy : c < y := lt_min h hc
  have hhalf : y ≤ (1/2:ℝ) := min_le_right _ _
  obtain ⟨v, hv, hv'⟩ := interval y (h0.trans_lt hy) (min_le_left _ _) (y-c) (sub_pos.mpr hy)
  have lo := residual T D hd bound v
  have hi := dist_triangle (T v) (y • v) ((1/2:ℝ) • v)
  simp only [dist_eq_norm] at hi
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hhalf), hv] at hi
  rw [hv] at lo
  linarith
#print axioms quarterTransfer
end SpectralTransfer

end

-- Mirror.lean
noncomputable section





/- Finite scalar identities. Input y j represents the reflected reading at s+j.
   n is R-2*s-2. The strip representation is a separate paper argument. -/

namespace SpectralTransfer
open Finset

def bend (y : ℕ → ℝ) (j : ℕ) : ℝ := y j - 2*y (j+1) + y (j+2)

theorem sumBend (y : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, bend y j = y 0 - y 1 - (y n - y (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold bend
    ring

theorem mirrorLoss (y : ℕ → ℝ) (n : ℕ)
    (h₂ : y n = y 2) (h₁ : y (n+1) = y 1) :
    y 0 - y 2 = ∑ j ∈ range n, bend y j := by
  rw [sumBend, h₂, h₁]
  ring

theorem partialLoss (y : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n)
    (h₂ : y n = y 2) (h₁ : y (n+1) = y 1)
    (pos : ∀ j < n, 0 ≤ bend y j) :
    0 ≤ ∑ j ∈ range m, bend y j ∧
    ∑ j ∈ range m, bend y j ≤ y 0 - y 2 := by
  rw [mirrorLoss y n h₂ h₁]
  exact ⟨sum_nonneg fun j hj => pos j (lt_of_lt_of_le (mem_range.mp hj) hm),
    sum_le_sum_of_subset_of_nonneg (range_mono hm)
      fun j hj _ => pos j (mem_range.mp hj)⟩

/-- Finite weighted covariance comparison. The folded kernel gives
    the pairwise sign, and the paper handles countable sums. -/
theorem foldedTilt (s : Finset ℕ) (w a u : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, 0 ≤ (a i-a j)*(u i-u j)) :
    (∑ i ∈ s, w i*a i)*(∑ j ∈ s, w j*u j) ≤
    (∑ i ∈ s, w i)*(∑ j ∈ s, w j*a j*u j) := by
  have H : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*((a i-a j)*(u i-u j)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (h i j)
  have e : (∑ i ∈ s, ∑ j ∈ s, w i*w j*((a i-a j)*(u i-u j))) =
      (∑ i ∈ s, w i)*(∑ j ∈ s, w j*a j*u j) +
      (∑ i ∈ s, w i*a i*u i)*(∑ j ∈ s, w j) -
      (∑ i ∈ s, w i*a i)*(∑ j ∈ s, w j*u j) -
      (∑ i ∈ s, w i*u i)*(∑ j ∈ s, w j*a j) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [e] at H
  linarith

#print axioms mirrorLoss
#print axioms partialLoss
#print axioms foldedTilt

/-- A witness can be at a moving index. The fixed-index upper bound must hold
    for all later admissible indices at each sufficiently fine cutoff. -/
theorem nestedBound (Q : ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ) (ok : ℕ → ℕ → ℕ → Prop) (q : ℕ → ℝ) (D δ : ℝ)
    (limit : ∀ ε : ℝ, 0 < ε → ∃ M, q M < D + ε)
    (upper : ∀ M, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∃ N, ∀ n ≥ N,
      ∀ s, ok k n s → Q k n s ≤ q M + ε ∨ s < M*d n)
    (witness : ∀ M, ∀ ε : ℝ, 0 < ε → ∀ K, ∃ k ≥ K, ∀ N, ∃ n ≥ N,
      ∃ s ≥ M*d n, ok k n s ∧ δ - ε ≤ Q k n s) :
    δ ≤ D := by
  by_contra! h
  let ε := (δ-D)/4
  have pos : 0 < ε := by unfold ε; linarith
  obtain ⟨M, hM⟩ := limit ε pos
  obtain ⟨K, hK⟩ := upper M ε pos
  obtain ⟨k, hk, hw⟩ := witness M ε pos K
  obtain ⟨N, hN⟩ := hK k hk
  obtain ⟨n, hn, s, hs, hok, hlo⟩ := hw N
  have hup := (hN n hn s hok).resolve_right (not_lt.mpr hs)
  unfold ε at *
  linarith

#print axioms nestedBound
end SpectralTransfer

end

-- Selector.lean
noncomputable section



/- Selection by explicit polynomial weights. No measure of an individual
   character occurs in the proof. -/


open MeasureTheory Filter Topology YangMills

namespace SpectralTransfer

theorem gateLower {z e : ℝ} (he : 0 < e) (hz : -1 ≤ e*z) (n : ℕ) :
    z + (n : ℝ) * (e * (max z 0)^2) ≤ (1+e*z)^(2*n)*z := by
  by_cases h : z ≤ 0
  · have hw : (1+e*z)^(2*n) ≤ (1:ℝ) :=
      pow_le_one₀ (by linarith) (by linarith [mul_nonpos_of_nonneg_of_nonpos he.le h])
    rw [max_eq_right h]
    simpa using mul_le_mul_of_nonpos_right hw h
  · have hp : 0 ≤ z := le_of_not_ge h
    rw [max_eq_left hp]
    have hx : 0 ≤ e*z := mul_nonneg he.le hp
    have hpow : 1+(n:ℝ)*(e*z) ≤ (1+e*z)^(2*n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, Nat.mul_succ, pow_add]
        have hb : 1+e*z ≤ (1+e*z)^2 := by nlinarith [sq_nonneg (e*z)]
        have hprod := mul_le_mul ih hb (by linarith) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (e*z))]
    calc
      _ = (1 + (n:ℝ)*(e*z))*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

theorem gateWitness (f : X → ℝ) (hf : Continuous f) (x : X) (hx : 0 < f x) :
    ∃ e : ℝ, 0 < e ∧ ∃ n : ℕ, 0 < ∫ y, (1+e*f y)^(2*n)*f y ∂μ := by
  obtain ⟨b,hb⟩ := (isCompact_range hf).bddBelow
  let e := (1+|b|)⁻¹
  have he : 0 < e := by unfold e; positivity
  have he' (y : X) : -1 ≤ e*f y := by
    unfold e
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1+|b|)]
    have h : b ≤ f y := hb (Set.mem_range_self y)
    linarith [neg_le_abs b]
  let g : X → ℝ := fun y => e * (max (f y) 0)^2
  have gc : Continuous g := continuous_const.mul ((hf.max continuous_const).pow 2)
  have gi : Integrable g μ := gc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have gp : 0 ≤ g := fun y => mul_nonneg he.le (sq_nonneg _)
  have gx : 0 < g x := by
    unfold g
    rw [max_eq_left hx.le]
    positivity
  have hi : 0 < ∫ y, g y ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero gc gi gp gx.ne'
  obtain ⟨n,hn⟩ := exists_nat_gt ((-(∫ y, f y ∂μ))/(∫ y, g y ∂μ))
  refine ⟨e,he,n,?_⟩
  have fi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have wc : Continuous (fun y => (1+e*f y)^(2*n)*f y) :=
    ((continuous_const.add (continuous_const.mul hf)).pow _).mul hf
  have pos : 0 < ∫ y, (f y + (n:ℝ)*g y) ∂μ := by
    rw [integral_add fi (gi.const_mul _), integral_const_mul]
    linarith [(div_lt_iff₀ hi).mp hn]
  exact pos.trans_le (integral_mono (fi.add (gi.const_mul _))
    (wc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => gateLower he (he' y) n))

theorem selectWilson {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    (h : T.Reconstructed) (f : Option T.Character → ℝ) (read : Reading T f)
    (mixed : ∀ e : ℝ, 0 < e → ∀ n : ℕ,
      (∫ y, (1+e*f (some y))^(2*n)*f (some y) ∂T.phaseMeasure) ≤ 0) :
    ∀ x, f (some x) ≤ 0 := by
  let _ := h.fullSupport
  let _ := h.normalized
  intro x
  by_contra! hx
  obtain ⟨e,he,n,hn⟩ := gateWitness T.phaseMeasure (fun y => f (some y))
    (resolve h read).1 x hx
  exact (mixed e he n).not_gt hn

#print axioms gateWitness
#print axioms selectWilson
end SpectralTransfer

end

-- Trains.lean
noncomputable section






open MeasureTheory Filter Topology YangMills YangMills.Wilson
open YangMills.Wilson.ObservablePhases
open scoped Classical

namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

theorem continuousSignature (h : T.Reconstructed) (w : SeparatedWord C) :
    Continuous (fun x => signature T x w) := by
  unfold signature ObservablePhases.read
  apply h.characterContinuity
  change Function.Injective (fun i : Fin w.val.length => (w.val.get i).1)
  intro i j he
  have hget := List.nodup_iff_injective_get.mp w.property
  let i' : Fin (w.val.map Prod.fst).length := ⟨i.val, by simp⟩
  let j' : Fin (w.val.map Prod.fst).length := ⟨j.val, by simp⟩
  have hs : (w.val.map Prod.fst).get i' = (w.val.map Prod.fst).get j' := by
    simpa [i', j', List.get_eq_getElem] using he
  have hij := congrArg Fin.val (hget hs)
  exact Fin.ext hij

variable {k : ℕ} {ι : Type} [Fintype ι]

def response (T : Hierarchy C) (w : SeparatedWord C) (a : Bool) (x : T.Character) :=
  if a then star (signature T x w) else signature T x w

def mixedTrain (T : Hierarchy C) (D : WilsonData R C)
    (w : Fin k → ι → SeparatedWord C) (a : Fin k → Bool)
    (c : Fin k → ι → ℂ) (L : ℕ) : ℂ :=
  ∑ r : Fin k → ι, (∏ j, c j (r j)) *
    ObservablePhases.read T none (train D (fun j => w j (r j)) a L)

theorem trainLimit (h : T.Reconstructed) (law : Law D T)
    (w : Fin k → ι → SeparatedWord C) (a : Fin k → Bool)
    (c : Fin k → ι → ℂ) :
    Tendsto (mixedTrain T D w a c) atTop
      (𝓝 (∫ x, ∏ j, ∑ i, c j i * response T (w j i) (a j) x ∂T.phaseMeasure)) := by
  let _ := h.normalized
  have hc (j : Fin k) (i : ι) :
      Continuous (fun x => response T (w j i) (a j) x) := by
    unfold response
    cases a j
    · exact continuousSignature h _
    · exact (continuousSignature h _).star
  let f (r : Fin k → ι) (x : T.Character) :=
    ∏ j, c j (r j) * response T (w j (r j)) (a j) x
  have hi (r : Fin k → ι) : Integrable (f r) T.phaseMeasure := by
    have cont : Continuous (f r) :=
      continuous_finsetProd _ fun j _ => continuous_const.mul (hc j (r j))
    exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (fun x => ∏ j, ∑ i, c j i * response T (w j i) (a j) x) =
      fun x => ∑ r, f r x := by
    funext x
    exact Fintype.prod_sum (fun j i => c j i * response T (w j i) (a j) x)
  rw [hexp, integral_finsetSum _ (fun r _ => hi r)]
  apply tendsto_finsetSum
  intro r _
  simp only [f, Finset.prod_mul_distrib, integral_const_mul]
  exact (law.trains k (fun j => w j (r j)) a).const_mul _
#print axioms trainLimit

/-- Any violation produces an eventually positive finite train with the indicated
    slot values. No convergence rate for the train or atom at x is required. -/
theorem trainViolation (h : T.Reconstructed) (law : Law D T)
    (f : T.Character → ℝ) (hf : Continuous f) (x : T.Character) (hx : 0 < f x) :
    ∃ e : ℝ, 0 < e ∧ ∃ n : ℕ,
    ∀ (w : Fin (2*n+1) → ι → SeparatedWord C) (a : Fin (2*n+1) → Bool)
      (c : Fin (2*n+1) → ι → ℂ) (center : Fin (2*n+1)),
    (∀ y j, (∑ i, c j i * response T (w j i) (a j) y) =
       if j = center then (f y : ℂ) else ((1 + e*f y : ℝ) : ℂ)) →
    ∀ᶠ L in atTop, 0 < (mixedTrain T D w a c L).re := by
  let _ := h.fullSupport
  let _ := h.normalized
  obtain ⟨e,he,n,hn⟩ := gateWitness T.phaseMeasure f hf x hx
  refine ⟨e,he,n,?_⟩
  intro w a c center slots
  have prodEq : (fun y => ∏ j, ∑ i, c j i * response T (w j i) (a j) y) =
      fun y => (((1 + e*f y)^(2*n) * f y : ℝ) : ℂ) := by
    funext y
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ center)]
    rw [slots y center, if_pos rfl]
    have heq : (∏ j ∈ Finset.univ.erase center, ∑ i, c j i * response T (w j i) (a j) y)
        = ∏ _j ∈ Finset.univ.erase center, ((1+e*f y : ℝ) : ℂ) := by
      exact Finset.prod_congr rfl fun j hj =>
        (slots y j).trans (if_neg (Finset.mem_erase.mp hj).1)
    rw [heq, Finset.prod_const]
    simp
  have hc := trainLimit h law w a c
  rw [prodEq, integral_complex_ofReal] at hc
  have hr := (Complex.continuous_re.tendsto _).comp hc
  exact hr.eventually (lt_mem_nhds hn)
#print axioms trainViolation

/-- The slot lists may vary across the sum. This allows the translations of
    the outer words to depend on each term of a signed form. -/
theorem trainComparison {J : Type} [Fintype J]
    (h : T.Reconstructed) (law : Law D T)
    (f : Option T.Character → ℝ) (read : Reading T f)
    (block : ∀ e : ℝ, 0 < e → ∀ n : ℕ,
      ∃ (w : J → Fin (2*n+1) → ι → SeparatedWord C)
        (a : J → Fin (2*n+1) → Bool) (c : J → Fin (2*n+1) → ι → ℂ),
      (∀ x, (∑ j, ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x) =
        (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) ∧
      (∀ᶠ L in atTop, (∑ j, mixedTrain T D (w j) (a j) (c j) L).re ≤ 0)) :
    ∀ x, f (some x) ≤ 0 := by
  let _ := h.normalized
  apply selectWilson h f read
  intro e he n
  obtain ⟨w,a,c,fac,sgn⟩ := block e he n
  let F (j : J) (x : T.Character) :=
    ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x
  have hc (j : J) (l : Fin (2*n+1)) (i : ι) :
      Continuous (fun x => response T (w j l i) (a j l) x) := by
    unfold response
    cases a j l
    · exact continuousSignature h _
    · exact (continuousSignature h _).star
  have hi (j : J) : Integrable (F j) T.phaseMeasure := by
    have hcont : Continuous (F j) := continuous_finsetProd _ fun l _ =>
      continuous_finsetSum _ fun i _ => continuous_const.mul (hc j l i)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Tendsto (fun L => ∑ j, mixedTrain T D (w j) (a j) (c j) L) atTop
      (𝓝 (∑ j, ∫ x, F j x ∂T.phaseMeasure)) :=
    tendsto_finsetSum _ (fun j _ => trainLimit h law (w j) (a j) (c j))
  have eq : (fun x => ∑ j, F j x) =
      (fun x => (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) := funext fac
  rw [← integral_finsetSum _ (fun j _ => hi j), eq, integral_complex_ofReal] at hl
  exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp hl) sgn
#print axioms trainComparison

/-- An admissible signed test. The length, number of sums, and number of
    summands in each slot may vary from test to test. -/
def CertifiedForm (D : WilsonData R C) (T : Hierarchy C)
    (f : Option T.Character → ℝ) : Prop :=
  Reading T f ∧ ∃ p q : ℕ, ∀ e : ℝ, 0 < e → ∀ n : ℕ,
    ∃ (w : Fin p → Fin (2*n+1) → Fin q → SeparatedWord C)
      (a : Fin p → Fin (2*n+1) → Bool) (c : Fin p → Fin (2*n+1) → Fin q → ℂ),
    (∀ x, (∑ j, ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x) =
      (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) ∧
    (∀ᶠ L in atTop, (∑ j, mixedTrain T D (w j) (a j) (c j) L).re ≤ 0)

/-- Transfer a mixed bound to the physical half-time step L. The actual
    realization, finite word decompositions and totality are paper inputs.
    The same scalar b is retained on the closed domain. -/
theorem selectedTimeBound {I : Type*} (h : T.Reconstructed) (law : Law D T)
    (P : Reconstruction.Phases T)
    (L : (P.phaseTheory T.selected).1.Operator)
    (v : I → (P.phaseTheory T.selected).1.carrier) (b : ℝ)
    (f : I → Option T.Character → ℝ)
    (cert : ∀ i, CertifiedForm D T (f i))
    (realize : ∀ i, f i (some T.selected) = ‖L (v i)‖^2 - b * ‖v i‖^2)
    (u : (P.phaseTheory T.selected).1.carrier)
    (hu : u ∈ closure (Set.range v)) :
    ‖L u‖^2 ≤ b * ‖u‖^2 := by
  have closed : IsClosed {z | ‖L z‖^2 ≤ b * ‖z‖^2} :=
    isClosed_le (L.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  refine closure_minimal ?_ closed hu
  rintro _ ⟨i, rfl⟩
  obtain ⟨r,p,q,block⟩ := cert i
  have hy := trainComparison (ι := Fin q) (J := Fin p) h law (f i) r block T.selected
  rw [realize] at hy
  exact sub_nonpos.mp hy
#print axioms selectedTimeBound
end SpectralTransfer

end

-- Span.lean
noncomputable section




open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {ι : Type*}

def rateSpace (S : H.Operator) (a : ℝ) : Submodule ℂ H.carrier where
  carrier := {v | ∃ M : ℝ, ∀ n : ℕ, ‖(S^n) v‖^2 ≤ a^n * M}
  zero_mem' := by exact ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨2*(M+N), fun n => ?_⟩
    rw [map_add]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) ?_
    nlinarith [hM n, hN n, sq_nonneg (‖(S^n) x‖ - ‖(S^n) y‖)]
  smul_mem' := by
    rintro z x ⟨M,hM⟩
    refine ⟨‖z‖^2*M, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_pow, ← mul_assoc, mul_comm (a^n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM n) (sq_nonneg _)

theorem sharpRate {S : H.Operator} (hs : IsSelfAdjoint S)
    {a : ℝ} (ha : 0 ≤ a) {v : H.carrier} (hv : v ∈ rateSpace S a) :
    ‖S v‖^2 ≤ a*‖v‖^2 := by
  obtain ⟨M,hM⟩ := hv
  by_cases hz : v = 0
  · simp [hz]
  have hp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hz) _
  by_contra! bad
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀ hp).mpr bad)
  obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => ‖(S^n) v‖^2) ha
    ⟨M,fun k => hM _⟩ b hb _ hp
  have aux := amplify (fun n => ‖(S^n) v‖^2) b (ha.trans hb.le)
    (by simpa using hp) (by simpa using ((lt_div_iff₀ hp).mp hb').le)
    (fun n => by simpa using momentCS S hs v n) k
  exact hk.not_ge (by simpa using aux)

/-- Only the individual generators need a prefactor. The Hilbert space
    estimate on the closure has sharp constant one. -/
theorem onComplement {S B : H.Operator} (hs : IsSelfAdjoint S) (hb : IsSelfAdjoint B)
    {a : ℝ} (ha : 0 ≤ a) (W : ι → H.carrier)
    (total : Dense (Submodule.span ℂ (Set.range W) : Set H.carrier))
    (hw : ∀ i, B (W i) ∈ rateSpace S a) (v : H.carrier) (hv : v ∈ B.kerᗮ) :
    ‖S v‖^2 ≤ a*‖v‖^2 := by
  let good : Set H.carrier := {x | ‖S x‖^2 ≤ a*‖x‖^2}
  have closed : IsClosed good := isClosed_le (S.continuous.norm.pow 2)
    (continuous_const.mul (continuous_norm.pow 2))
  have sub : Submodule.span ℂ (Set.range W) ≤
      (rateSpace S a).comap B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  have allB (u : H.carrier) : B u ∈ good := by
    change u ∈ B ⁻¹' good
    exact closure_minimal (fun x hx => sharpRate hs ha (sub hx))
      (closed.preimage B.continuous) (total u)
  have he : ContinuousLinearMap.adjoint B = B := hb
  rw [ContinuousLinearMap.orthogonal_ker, he] at hv
  apply closure_minimal (s := (B.range : Set H.carrier)) _ closed hv
  rintro _ ⟨u,rfl⟩
  exact allB u
#print axioms onComplement

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem generatorRate (h : T.Reconstructed) (P : Reconstruction.Phases T)
    (S : ∀ x, (P.phaseTheory x).1.Operator)
    (hs : ∀ x, IsSelfAdjoint (S x)) (hc : ∀ x v, ‖S x v‖ ≤ ‖v‖)
    (V : ∀ x, (P.phaseTheory x).1.carrier)
    (F : ℕ → Option T.Character → ℝ)
    (read : ∀ n, Reading T (F n))
    (gram : ∀ n x, F n (some x) = ‖((S x)^n) (V x)‖ ^ 2)
    {a : ℝ} (ha : 0 ≤ a)
    (mixed : ∃ M : ℝ, ∀ n : ℕ, F n none ≤ a^n * M) :
    V T.selected ∈ rateSpace (S T.selected) a := by
  obtain ⟨M,hM⟩ := mixed
  refine ⟨‖V T.selected‖^2, fun n => ?_⟩
  have contract (x) (v : (P.phaseTheory x).1.carrier) (m : ℕ) :
      ‖((S x)^m) v‖ ≤ ‖v‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hc x _).trans ih
  have eq (m : ℕ) (x) : F (n*m) (some x) = ‖(((S x)^n)^m) (V x)‖^2 := by
    rw [gram, pow_mul]
  have step : F (n*1) (some T.selected) ≤ a^n * F (n*0) (some T.selected) := by
    refine wilsonTransfer h (fun m => F (n*m)) (fun m => read _) ?_ ?_ ?_
      (pow_nonneg ha n) (dyadicSmall (f := fun m => F (n*m) none) (pow_nonneg ha n)
        ⟨M,fun k => by rw [← pow_mul]; exact hM _⟩)
    · intro m x
      rw [eq]
      exact sq_nonneg _
    · intro x
      rw [eq,eq,pow_one,pow_zero,one_apply_eq_self]
      exact pow_le_pow_left₀ (norm_nonneg _) (contract x _ n) _
    · intro m x
      rw [eq,eq,eq,pow_zero,one_apply_eq_self]
      exact momentCS _ ((hs x).pow n) _ _
  simpa only [eq, pow_one, pow_zero, one_apply_eq_self] using step
#print axioms generatorRate
end SpectralTransfer

end

-- Words.lean
noncomputable section




open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

structure PositiveWord (C : WilsonFamily G) where
  w : SeparatedWord C
  positive : ∀ x ∈ w.val.map Prod.fst, 0 < x timeAxis

def advance (s : ℝ) (x : Spacetime) : Spacetime :=
  x + EuclideanSpace.single timeAxis s

def flipTime (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun a => if a = timeAxis then -x a else x a)

lemma flip_inj : Function.Injective flipTime := by
  have inv : Function.Involutive flipTime := by
    intro x
    ext i
    by_cases hi : i = timeAxis <;> simp [flipTime,hi]
  exact inv.injective

def later (s : ℝ) (A : PositiveWord C) : Word C :=
  A.w.val.map (fun p => (advance s p.1,p.2))

def crossWord (D : WilsonData R C) (A B : PositiveWord C) (s t : ℝ) : Word C :=
  reflected D (later s A) ++ later t B

theorem crossNodup (D : WilsonData R C) (A B : PositiveWord C) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ((crossWord D A B s t).map Prod.fst).Nodup := by
  have key : (crossWord D A B s t).map Prod.fst =
      ((A.w.val.map Prod.fst).map (flipTime ∘ advance s)).reverse ++
      (B.w.val.map Prod.fst).map (advance t) := by
    simp only [crossWord, reflected, later, List.map_append, List.map_map,
      List.map_reverse]
    rfl
  have inj (r : ℝ) : Function.Injective (advance r) := fun _ _ e => add_right_cancel e
  rw [key,List.nodup_append]
  refine ⟨List.nodup_reverse.mpr (A.w.property.map (flip_inj.comp (inj s))), B.w.property.map (inj t), ?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have contra := congrArg (fun z : Spacetime => z timeAxis) he
  simp [Function.comp,flipTime,advance] at contra
  linarith [A.positive x hx,B.positive y hy]

def crossTerm (T : Hierarchy C) (D : WilsonData R C) (A B : PositiveWord C)
    (s t : ℝ) (z : ℂ) (p : Option T.Character) :=
  (z * ObservablePhases.read T p (crossWord D A B s t)).re

lemma crossReading (T : Hierarchy C) (D : WilsonData R C) (A B : PositiveWord C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) : Reading T (crossTerm T D A B s t z) := by
  let w := crossWord D A B s t
  apply Reading.atom (fun i : Fin w.length => T.project (w.get i).2)
    (WithLp.toLp 2 (fun i : Fin w.length => (w.get i).1)) _ z
  change Function.Injective (fun i : Fin w.length => (w.get i).1)
  intro i j he
  have hget := List.nodup_iff_injective_get.mp (crossNodup D A B hs ht)
  let i' : Fin (w.map Prod.fst).length := ⟨i.val, by simp⟩
  let j' : Fin (w.map Prod.fst).length := ⟨j.val, by simp⟩
  have e : (w.map Prod.fst).get i' = (w.map Prod.fst).get j' := by
    simpa [i',j', List.get_eq_getElem] using he
  have hij := congrArg Fin.val (hget e)
  exact Fin.ext hij

def pairWord (D : WilsonData R C) (A : PositiveWord C) (s t : ℝ) : Word C :=
  reflected D (later s A) ++ later t A

theorem pairNodup (D : WilsonData R C) (A : PositiveWord C) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ((pairWord D A s t).map Prod.fst).Nodup := by
  exact crossNodup D A A hs ht

def term (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    (s t : ℝ) (z : ℂ) (p : Option T.Character) :=
  (z * ObservablePhases.read T p (pairWord D A s t)).re

lemma termReading (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) : Reading T (term T D A s t z) := by
  exact crossReading T D A A hs ht z

def difference (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    (h t : ℝ) (p : Option T.Character) :=
  term T D A 0 t 1 p + term T D A h t (-1) p +
    (term T D A 0 (t+h) (-1) p + term T D A h (t+h) 1 p)

theorem differenceReading (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (difference T D A h t) :=
  .add (.add (termReading T D A le_rfl ht 1) (termReading T D A hh ht (-1)))
    (.add (termReading T D A le_rfl (add_nonneg ht hh) (-1))
      (termReading T D A hh (add_nonneg ht hh) 1))
#print axioms differenceReading
end SpectralTransfer

end

-- Bridge.lean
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

end

-- Band.lean
noncomputable section



open MeasureTheory YangMills Filter Topology
namespace SpectralTransfer

/-- A bounded version off the forward cone. -/
def heat (t : ℝ) (p : Spacetime) := Real.exp (-t * max (time p) 0)
def weight (h : ℝ) (p : Spacetime) := (1 - heat h p)^2
def kernel (h t : ℝ) (p : Spacetime) := heat t p * weight h p

theorem heatAdd (s t : ℝ) (p : Spacetime) :
    heat (s+t) p = heat s p * heat t p := by
  unfold heat
  rw [← Real.exp_add]
  congr 1
  ring

theorem heatPow (n : ℕ) (t : ℝ) (p : Spacetime) :
    heat (n*t) p = heat t p ^ n := by
  unfold heat
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem heatRange {t : ℝ} (ht : 0 ≤ t) (p : Spacetime) :
    0 ≤ heat t p ∧ heat t p ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _))⟩

theorem continuousHeat (t : ℝ) : Continuous (heat t) := by
  have c : Continuous time := by unfold time; fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (c.max continuous_const))

variable (μ : Measure Spacetime) [IsFiniteMeasure μ]
theorem heatInt {t : ℝ} (ht : 0 ≤ t) : Integrable (heat t) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (continuousHeat t).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (heatRange ht p).1]
  exact (heatRange ht p).2

theorem kernelInt {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : Integrable (kernel h t) μ := by
  have c : Continuous (kernel h t) :=
    (continuousHeat t).mul ((continuous_const.sub (continuousHeat h)).pow 2)
  refine (integrable_const (μ := μ) (1:ℝ)).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  unfold kernel weight
  rw [Real.norm_of_nonneg (mul_nonneg (heatRange ht p).1 (sq_nonneg _))]
  exact mul_le_one₀ (heatRange ht p).2 (sq_nonneg _)
    (pow_le_one₀ (sub_nonneg.mpr (heatRange hh p).2) (sub_le_self _ (heatRange hh p).1))

/-- Pointwise domination avoids all exchanges of large-time and phase limits. -/
theorem kernelDom {h t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (n : ℕ) (p : Spacetime) :
    b^n * max (kernel h t p - b * kernel h 0 p) 0 ≤ kernel h (n*t) p := by
  have w : 0 ≤ weight h p := sq_nonneg _
  have z : heat 0 p = 1 := by simp [heat]
  unfold kernel
  rw [z,one_mul,heatPow,← sub_mul]
  by_cases hx : b ≤ heat t p
  · rw [max_eq_left (mul_nonneg (sub_nonneg.mpr hx) w)]
    apply mul_le_mul (pow_le_pow_left₀ hb hx n) _ (mul_nonneg (sub_nonneg.mpr hx) w)
      (pow_nonneg (heatRange ht p).1 _)
    exact mul_le_of_le_one_left w ((sub_le_self _ hb).trans (heatRange ht p).2)
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) w),
        mul_zero]
    exact mul_nonneg (pow_nonneg (heatRange ht p).1 _) w

theorem integralDom {h t b : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (hb : 0 ≤ b) (n : ℕ) :
    b^n * max ((∫ p, kernel h t p ∂μ) - b*(∫ p, kernel h 0 p ∂μ)) 0 ≤
      ∫ p, kernel h (n*t) p ∂μ := by
  have hi := (kernelInt μ hh ht).sub ((kernelInt μ hh le_rfl).const_mul b)
  have im := hi.sup (integrable_const (0:ℝ))
  have le : max ((∫ p, kernel h t p ∂μ) - b*(∫ p, kernel h 0 p ∂μ)) 0 ≤
      ∫ p, max (kernel h t p - b*kernel h 0 p) 0 ∂μ := by
    apply max_le
    · rw [← integral_const_mul,← integral_sub (kernelInt μ hh ht)
        ((kernelInt μ hh le_rfl).const_mul b)]
      exact integral_mono hi im (fun p => le_max_left _ _)
    · exact integral_nonneg fun p => le_max_right _ _
  refine le_trans (mul_le_mul_of_nonneg_left le (pow_nonneg hb n)) ?_
  rw [← integral_const_mul]
  exact integral_mono (im.const_mul _) (kernelInt μ hh (by positivity))
    (fun p => kernelDom ht hb n p)

theorem noBand {h δ : ℝ} (hh : 0 < h)
    (small : ∃ M : ℝ, ∀ n : ℕ, (∫ p, kernel h (n*1) p ∂μ) ≤ Real.exp (-δ)^n * M) :
    ∀ᵐ p ∂μ, ¬ (0 < time p ∧ time p < δ) := by
  obtain ⟨M,hM⟩ := small
  have each (r : ℚ) : ∀ᵐ p ∂μ, Real.exp (-δ) < (r:ℝ) →
      kernel h 1 p - r * kernel h 0 p ≤ 0 := by
    by_cases hr : Real.exp (-δ) < (r:ℝ)
    · let g (p : Spacetime) := max (kernel h 1 p - r * kernel h 0 p) 0
      have hi : Integrable g μ := ((kernelInt μ hh.le zero_le_one).sub
        ((kernelInt μ hh.le le_rfl).const_mul (r:ℝ))).sup (integrable_const (0:ℝ))
      have hp : 0 ≤ g := fun p => le_max_right _ _
      have hz : (∫ p, g p ∂μ) = 0 := by
        apply le_antisymm _ (integral_nonneg hp)
        by_contra! bad
        obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => ∫ p, kernel h (n*1) p ∂μ)
          (Real.exp_pos (-δ)).le ⟨M,fun k => hM _⟩ _ hr _ bad
        apply hk.not_ge
        rw [← integral_const_mul]
        exact integral_mono (hi.const_mul _) (kernelInt μ hh.le (by positivity))
          fun p => kernelDom zero_le_one ((Real.exp_pos _).le.trans hr.le) _ p
      filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp hz] with p e
      exact fun _ => (le_max_left _ _).trans (le_of_eq e)
    · exact Eventually.of_forall fun _ h => False.elim (hr h)
  filter_upwards [ae_all_iff.mpr each] with p hp
  rintro ⟨pos,lt⟩
  have ht : Real.exp (-δ) < heat 1 p := by
    unfold heat
    rw [max_eq_left pos.le,neg_one_mul]
    exact Real.exp_lt_exp.mpr (neg_lt_neg lt)
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ht
  have hw : 0 < weight h p := by
    apply pow_pos
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    rw [max_eq_left pos.le]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) pos
  have e := hp r hr
  unfold kernel at e
  rw [show heat 0 p = 1 by simp [heat],one_mul,← sub_mul] at e
  exact (mul_pos (sub_pos.mpr hr') hw).not_ge e
#print axioms noBand
end SpectralTransfer

end

-- Laplace.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

abbrev diagonal (P : Reconstruction.Phases T) (x : T.Character)
    (v : (P.phaseTheory x).1.carrier) := (P.phaseTheory x).2.energyMomentum.diagonal v

/-- Only the single-word Euclidean diagonal and local approximation remain.
    The Laplace representation refers to the actual W0 energy-momentum measure. -/
structure WickData (P : Reconstruction.Phases T)
    (D : WilsonData R C) (A : ι → PositiveWord C) where
  V : ∀ x, ι → (P.phaseTheory x).1.carrier
  pair : ∀ x i s t, 0 ≤ s → 0 ≤ t →
    (ObservablePhases.read T (some x) (pairWord D (A i) s t)).re =
      ∫ p, heat (s+t) p ∂(diagonal P x (V x i))

structure LaplaceData (P : Reconstruction.Phases T) (D : WilsonData R C)
    (A : ι → PositiveWord C) extends WickData P D A where
  approx : ∀ x w, ((P.phaseTheory x).2.fields.vector w).1 ∈
    (Submodule.span ℂ (Set.range (V x))).topologicalClosure

theorem laplaceDifference (L : WickData P D A) (hh : 0 ≤ h)
    (i : ι) (x : T.Character) {t : ℝ} (ht : 0 ≤ t) :
    difference T D (A i) h t (some x) = ∫ p, kernel h t p ∂(diagonal P x (L.V x i)) := by
  let μ := diagonal P x (L.V x i)
  unfold difference term
  simp only [one_mul,neg_mul,Complex.neg_re]
  rw [L.pair x i 0 t le_rfl ht,L.pair x i h t hh ht,
      L.pair x i 0 (t+h) le_rfl (add_nonneg ht hh),
      L.pair x i h (t+h) hh (add_nonneg ht hh),zero_add,zero_add]
  have ia := heatInt μ ht
  have ib : Integrable (fun p => -heat (h+t) p) μ := (heatInt μ (add_nonneg hh ht)).neg
  have ic : Integrable (fun p => -heat (t+h) p) μ := (heatInt μ (add_nonneg ht hh)).neg
  have id' := heatInt μ (add_nonneg hh (add_nonneg ht hh))
  rw [← integral_neg, ← integral_neg, ← integral_add ia ib, ← integral_add ic id',
    ← integral_add (show Integrable (fun p => heat t p + -heat (h+t) p) μ from ia.add ib)
      (show Integrable (fun p => -heat (t+h) p + heat (h+(t+h)) p) μ from ic.add id')]
  apply integral_congr_ae
  filter_upwards with p
  simp only [kernel,weight,heatAdd]
  ring

/-- Open-positive phase measure upgrades a mixed exponential rate to sharp
    contraction of every single phase difference at every positive time. -/
theorem sharpLaplace (r : T.Reconstructed) (L : WickData P D A) (hh : 0 ≤ h)
    (m : MixedDecayBound T D A h δ) (i : ι) (x : T.Character) (t : ℝ) (ht : 0 ≤ t) :
    difference T D (A i) h t (some x) ≤ Real.exp (-δ*t) * difference T D (A i) h 0 (some x) := by
  let _ := r.normalized
  let _ := r.fullSupport
  let F (s : ℝ) (y : T.Character) := difference T D (A i) h s (some y)
  have cont (s) (hs : 0 ≤ s) : Continuous (F s) :=
    (resolve r (differenceReading T D (A i) hh hs)).1
  by_contra! bad
  have pos : 0 ≤ F 0 x := by
    unfold F
    rw [laplaceDifference L hh i x le_rfl]
    exact integral_nonneg fun p => mul_nonneg (heatRange le_rfl p).1 (sq_nonneg _)
  have existsb : ∃ b : ℝ, Real.exp (-δ*t) < b ∧ b * F 0 x < F t x := by
    rcases pos.eq_or_lt with e|p
    · refine ⟨Real.exp (-δ*t)+1, by linarith, ?_⟩
      change Real.exp (-δ*t) * F 0 x < F t x at bad
      rwa [← e, mul_zero] at bad ⊢
    · obtain ⟨b,hb,hu⟩ := exists_between ((lt_div_iff₀ p).mpr bad)
      exact ⟨b,hb,(lt_div_iff₀ p).mp hu⟩
  obtain ⟨b,hb,hu⟩ := existsb
  let g (y : T.Character) := max (F t y - b * F 0 y) 0
  have gc : Continuous g := ((cont t ht).sub (continuous_const.mul (cont 0 le_rfl))).max
    continuous_const
  have gi := gc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
    (HasCompactSupport.of_compactSpace _)
  have gx : 0 < g x := lt_of_lt_of_le (sub_pos.mpr hu) (le_max_left _ _)
  have gp := integral_pos_of_integrable_nonneg_nonzero gc gi
    (show 0 ≤ g from fun y => le_max_right _ _) gx.ne'
  obtain ⟨M,hM⟩ := m i
  obtain ⟨k,hk⟩ := dyadicSmall (f := fun n => difference T D (A i) h (n*t) none)
    (Real.exp_pos (-δ*t)).le ⟨M,fun j => by
      rw [← Real.exp_nat_mul,show ((2^j:ℕ):ℝ)*(-δ*t) = -δ*(((2^j:ℕ):ℝ)*t) by ring]
      exact hM _ (by positivity)⟩ b hb _ gp
  apply hk.not_ge
  have hn : 0 ≤ ((2^k:ℕ):ℝ)*t := by positivity
  rw [← (resolve r (differenceReading T D (A i) hh hn)).2,← integral_const_mul]
  refine integral_mono (gi.const_mul _) ((cont _ hn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ?_
  intro y
  change b^(2^k:ℕ) * max (difference T D (A i) h t (some y) -
    b * difference T D (A i) h 0 (some y)) 0 ≤ difference T D (A i) h _ (some y)
  rw [laplaceDifference L hh i y ht,laplaceDifference L hh i y le_rfl,laplaceDifference L hh i y hn]
  exact integralDom _ hh ht ((Real.exp_pos _).le.trans hb.le) _
#print axioms sharpLaplace

def band (δ : ℝ) := {p : Spacetime | 0 < time p ∧ time p < δ}

theorem measurableBand (δ : ℝ) : MeasurableSet (band δ) := by
  have c : Continuous time := by unfold time; fun_prop
  exact (isOpen_lt continuous_const c).measurableSet.inter
    (isOpen_lt c continuous_const).measurableSet

theorem phaseBand (r : T.Reconstructed) (L : WickData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) (i : ι) (x : T.Character) :
    diagonal P x (L.V x i) (band δ) = 0 := by
  suffices e : ∀ᵐ p ∂diagonal P x (L.V x i), p ∉ band δ by
    simpa using ae_iff.mp e
  refine noBand _ hh ⟨difference T D (A i) h 0 (some x),fun n => ?_⟩
  rw [← laplaceDifference L hh.le i x (by positivity),← Real.exp_nat_mul,
    show (n:ℝ)*(-δ) = -δ*(n*1) by ring]
  exact sharpLaplace r L hh.le m i x _ (by positivity)
#print axioms phaseBand
end SpectralTransfer

end

-- Physical.lean
noncomputable section



open MeasureTheory YangMills YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

/-- Direct use of the original joint PVM, without an abstract OS operator. -/
theorem nullProjection (E : EnergyMomentumMeasure H) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) :
    E.diagonal v B = 0 ↔ E.projection B v = 0 := by
  have eq := E.diagonalIdentity hb v
  have self : inner ℂ (E.projection B v) (E.projection B v) =
      inner ℂ v (E.projection B v) := by
    have e := ContinuousLinearMap.adjoint_inner_left (E.projection B) (E.projection B v) v
    rw [E.selfAdjoint hb, ← ContinuousLinearMap.comp_apply, E.intersection hb hb,
      Set.inter_self] at e
    exact e
  rw [← measureReal_eq_zero_iff, ← inner_self_eq_zero (𝕜 := ℂ) (x := E.projection B v), self, ← eq]
  simp

theorem vacuumAtom (w0 : Q.W0) (v : H.carrier)
    (hv : inner ℂ Q.fields.vacuum.1 v = 0) :
    Q.energyMomentum.diagonal v {0} = 0 := by
  let E := Q.energyMomentum
  let B : Set Spacetime := {0}
  have hb : MeasurableSet B := measurableSet_singleton _
  let u := E.projection B v
  have geom : E.projection Bᶜ u = 0 := by
    unfold u
    rw [← ContinuousLinearMap.comp_apply, E.intersection hb.compl hb,
      Set.compl_inter_self, E.empty]
    rfl
  have ae : ∀ᵐ p ∂E.diagonal u, p = 0 :=
    ae_iff.mpr ((nullProjection E hb.compl u).mpr geom)
  have fix (y : Spacetime) : Q.translations.operator y u = u := by
    have char : charFun (E.diagonal u) y = charFun (E.diagonal u) 0 := by
      rw [charFun_apply,charFun_apply]
      apply integral_congr_ae
      filter_upwards [ae] with p hp
      simp [hp]
    change charFun (Q.energyMomentum.diagonal u) y =
        charFun (Q.energyMomentum.diagonal u) 0 at char
    rw [w0.spectralRepresentation,w0.spectralRepresentation,
      Q.translations.identity,ContinuousLinearMap.id_apply] at char
    have normeq : ‖u - Q.translations.operator y u‖^2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), char, inner_self_eq_norm_sq,
        Q.translations.unitary]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp normeq))).symm
  obtain ⟨z,hz⟩ := w0.uniqueVacuum u fix
  rw [← measureReal_eq_zero_iff]
  have e := E.diagonalIdentity hb v
  change _ = inner ℂ v u at e
  rw [← hz, inner_smul_right, ← inner_conj_symm, hv] at e
  simpa using e

theorem coneSupport (w0 : Q.W0) (v : H.carrier) :
    ∀ᵐ p ∂Q.energyMomentum.diagonal v, p ∈ forwardCone := by
  have c : Continuous time := by unfold time; fun_prop
  have d : Continuous spatial := by unfold spatial; fun_prop
  have hb : MeasurableSet forwardCone := (isClosed_le d.norm c).measurableSet
  apply ae_iff.mpr
  apply (nullProjection Q.energyMomentum hb.compl v).mpr
  rw [w0.positiveEnergy]
  rfl

theorem positiveSupport (w0 : Q.W0) (v : H.carrier)
    (hv : inner ℂ Q.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂Q.energyMomentum.diagonal v, 0 < time p := by
  have ae : ∀ᵐ p ∂Q.energyMomentum.diagonal v, p ≠ 0 :=
    ae_iff.mpr (by simpa using vacuumAtom w0 v hv)
  filter_upwards [coneSupport w0 v,ae] with p hp hn
  change ‖spatial p‖ ≤ time p at hp
  by_contra! h
  have hs := norm_le_zero_iff.mp (hp.trans h)
  have ht : time p = 0 := le_antisymm h ((norm_nonneg _).trans hp)
  apply hn
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ht
  · exact congrArg (fun z : Space => z j) hs
#print axioms positiveSupport

def SelectedPhaseDecayBound (Q : WightmanTheory H Λ) (δ : ℝ) : Prop :=
  ∀ (v : H.carrier), inner ℂ Q.fields.vacuum.1 v = 0 → ∀ t : ℝ, 0 ≤ t →
    0 ≤ (∫ p, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v) ∧
    (∫ p, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v) ≤ Real.exp (-δ*t)*‖v‖^2

theorem bandToDecay (w0 : Q.W0) {δ : ℝ} (gap : Q.energyMomentum.projection (band δ) = 0) :
    SelectedPhaseDecayBound Q δ := by
  intro v hv t ht
  let μ := Q.energyMomentum.diagonal v
  have hb : μ (band δ) = 0 := (nullProjection _ (measurableBand δ) v).mpr (by rw [gap];rfl)
  have ae : ∀ᵐ p ∂μ, p ∉ band δ := ae_iff.mpr (by simpa using hb)
  have hp := positiveSupport w0 v hv
  have total : μ.real Set.univ = ‖v‖^2 := by
    have eq := Q.energyMomentum.diagonalIdentity MeasurableSet.univ v
    rw [Q.energyMomentum.univ,ContinuousLinearMap.id_apply] at eq
    have e := congrArg Complex.re eq
    simpa only [Complex.ofReal_re,show (inner ℂ v v).re = ‖v‖^2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) v] using e
  have same : (∫ p, Real.exp (-t*time p) ∂μ) = ∫ p, heat t p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp] with p pos
    simp [heat,max_eq_left pos.le]
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  rw [same,← total, mul_comm,← smul_eq_mul,← integral_const]
  apply integral_mono_ae (heatInt μ ht) (integrable_const _)
  filter_upwards [hp,ae] with p pos out
  change heat t p ≤ Real.exp (-δ*t)
  apply Real.exp_le_exp.mpr
  have low : δ ≤ time p := le_of_not_gt (fun h => out ⟨pos,h⟩)
  rw [max_eq_left pos.le,neg_mul,neg_mul,mul_comm δ]
  exact neg_le_neg (mul_le_mul_of_nonneg_left low ht)
#print axioms bandToDecay

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

theorem allBands (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) (x : T.Character) :
    (P.phaseTheory x).2.energyMomentum.projection (band δ) = 0 := by
  let Q := (P.phaseTheory x).2
  let J := Q.energyMomentum.projection (band δ)
  have sub : Submodule.span ℂ (Set.range (L.V x)) ≤ J.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L.toWickData hh m i x)
  have closed : IsClosed (J.ker : Set (P.phaseTheory x).1.carrier) := J.isClosed_ker
  have w1 := (P.source x).axioms.w1.domain
  have domain : Q.fields.domain ≤ J.ker := by
    change (P.phaseTheory x).2.fields.domain ≤ J.ker
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact closure_minimal (fun _ hx => sub hx) closed (L.approx x w)
  apply ContinuousLinearMap.ext
  intro v
  exact closure_minimal (fun _ hx => domain hx) closed (w1.denseDomain v)

theorem physicalTransfer (r : T.Reconstructed) (L : LaplaceData P D A) (hh : 0 < h)
    (m : MixedDecayBound T D A h δ) : SelectedPhaseDecayBound T.theory δ := by
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact bandToDecay (P.source T.selected).axioms.w0 (allBands r L hh m T.selected)
#print axioms physicalTransfer
end SpectralTransfer

end

-- Cluster.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson Filter Topology
open YangMills.Wilson.ObservablePhases
open scoped ComplexConjugate
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

/-- A second route. This is ordinary scalar clustering of the original
    separating family. Time differences alone do not imply this assumption. -/
def MixedCluster (T : Hierarchy C) (D : WilsonData R C) : Prop :=
  ∀ w : SeparatedWord C,
    Tendsto (fun n : ℕ => ObservablePhases.read T none
      (train D (fun _ : Fin 2 => w) (fun j => decide (j = 1)) n)) atTop
      (𝓝 ((Complex.normSq (ObservablePhases.read T none w.val) : ℝ) : ℂ))

theorem signatureMean (r : T.Reconstructed) (w : SeparatedWord C) :
    (∫ x, signature T x w ∂T.phaseMeasure) = ObservablePhases.read T none w.val := by
  unfold signature ObservablePhases.read
  apply r.mixture
  change Function.Injective (fun i : Fin w.val.length => (w.val.get i).1)
  intro i j e
  let i' : Fin (w.val.map Prod.fst).length := ⟨i.val,by simp⟩
  let j' : Fin (w.val.map Prod.fst).length := ⟨j.val,by simp⟩
  have eq : (w.val.map Prod.fst).get i' = (w.val.map Prod.fst).get j' := by
    simpa [i',j',List.get_eq_getElem] using e
  have h := congrArg Fin.val (List.nodup_iff_injective_get.mp w.property eq)
  exact Fin.ext h

theorem singleCharacter (r : T.Reconstructed) (law : Law D T) (cl : MixedCluster T D) :
    Subsingleton T.Character := by
  let _ := r.normalized
  let _ := r.fullSupport
  have constant (w : SeparatedWord C) (y : T.Character) :
      signature T y w = ObservablePhases.read T none w.val := by
    let f (x : T.Character) := signature T x w
    let a := ObservablePhases.read T none w.val
    have fc : Continuous f := continuousSignature r w
    have fi := fc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
      (HasCompactSupport.of_compactSpace _)
    have val : (∫ x, Complex.normSq (f x) ∂T.phaseMeasure) = Complex.normSq a := by
      have eq := tendsto_nhds_unique
        (law.trains 2 (fun _ => w) (fun j => decide (j = 1))) (cl w)
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simpa [Fin.prod_univ_two,Complex.star_def,Complex.mul_conj,f,a] using eq
    let g (x : T.Character) := Complex.normSq (f x - a)
    have gc : Continuous g := Complex.continuous_normSq.comp (fc.sub continuous_const)
    have gi := gc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
      (HasCompactSupport.of_compactSpace _)
    have ni : Integrable (fun y => Complex.normSq (f y)) T.phaseMeasure := (Complex.continuous_normSq.comp fc).integrable_of_hasCompactSupport
      (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
    have ci : Integrable (fun x => f x * conj a) T.phaseMeasure := fi.mul_const _
    have mean : (∫ x, f x ∂T.phaseMeasure) = a := signatureMean r w
    have zero : (∫ x, g x ∂T.phaseMeasure) = 0 := by
      simp only [g,Complex.normSq_sub]
      have h1 : Integrable (fun y => Complex.normSq (f y) + Complex.normSq a) T.phaseMeasure :=
        ni.add (integrable_const _)
      have h2 : Integrable (fun y => 2 * (f y * conj a).re) T.phaseMeasure :=
        ci.re.const_mul _
      rw [integral_sub h1 h2,
        integral_add ni (integrable_const _),integral_const_mul,show (∫ y, (f y * conj a).re ∂T.phaseMeasure) = (∫ y, f y * conj a ∂T.phaseMeasure).re from integral_re ci,
        integral_mul_const,mean,val,Complex.mul_conj,Complex.ofReal_re,
        integral_const,probReal_univ,one_smul]
      ring
    suffices g y = 0 from sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
    by_contra bad
    exact (integral_pos_of_integrable_nonneg_nonzero gc gi
      (show 0 ≤ g from fun _ => Complex.normSq_nonneg _) bad).ne' zero
  constructor
  intro x y
  apply law.separates
  exact funext fun w => (constant w x).trans (constant w y).symm

theorem clusteredTable (r : T.Reconstructed) (law : Law D T) (cl : MixedCluster T D)
    {n : ℕ} (a : Fin n → T.Tag) (p : Points n) (hp : p ∈ WilsonFamily.separated n) :
    T.correlation none a p = T.correlation (some T.selected) a p := by
  let _ := r.normalized
  let _ := singleCharacter r law cl
  rw [← r.mixture a p hp]
  have e : (fun x => T.correlation (some x) a p) =
      (fun _ : T.Character => T.correlation (some T.selected) a p) := by
    funext x
    rw [Subsingleton.elim x T.selected]
  rw [e,integral_const,probReal_univ,one_smul]
#print axioms singleCharacter
#print axioms clusteredTable
end SpectralTransfer

end

-- Separation.lean
noncomputable section



open MeasureTheory YangMills YangMills.Wilson Filter Topology
open YangMills.Wilson.ObservablePhases
open scoped ComplexConjugate
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def moveWord (w : SeparatedWord C) (n : ℕ) : SeparatedWord C :=
  ⟨w.val.map fun p => (advance n p.1,p.2),by
    have inj : Function.Injective (advance n) := fun _ _ e => add_right_cancel e
    have hd := w.property.map inj
    rw [List.map_map] at hd ⊢
    exact hd⟩

def duo (u v : SeparatedWord C) (j : Fin 2) := if j = 0 then u else v
def leftStar (j : Fin 2) := decide (j = 0)

theorem moveTrain (D : WilsonData R C) (u v : SeparatedWord C) (n k : ℕ) :
    train D (duo u (moveWord v k)) leftStar n =
    train D (duo u v) leftStar (k+n) := by
  have add (p : Spacetime) :
      advance k p + EuclideanSpace.single timeAxis (n:ℝ) =
        p + EuclideanSpace.single timeAxis ((k:ℝ)+n) := by
    ext i
    by_cases hi : i = timeAxis <;> simp [advance,hi,add_assoc]
  simp [train,duo,leftStar,List.ofFn_succ,moveWord,List.map_map,Function.comp_def,add]

theorem moveMoment (law : Law D T) (u v : SeparatedWord C) (k : ℕ) :
    (∫ x, conj (signature T x u) * signature T x (moveWord v k) ∂T.phaseMeasure) =
      ∫ x, conj (signature T x u) * signature T x v ∂T.phaseMeasure := by
  have lim := (law.trains 2 (duo u v) leftStar).comp
    (show Tendsto (fun n : ℕ => k+n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)
  have lim' := law.trains 2 (duo u (moveWord v k)) leftStar
  simp only [moveTrain] at lim'
  have eq := tendsto_nhds_unique lim' lim
  simpa [Fin.prod_univ_two,leftStar,duo,Complex.star_def] using eq

theorem moveSignature (r : T.Reconstructed) (law : Law D T)
    (w : SeparatedWord C) (k : ℕ) (x : T.Character) :
    signature T x (moveWord w k) = signature T x w := by
  let _ := r.normalized
  let _ := r.fullSupport
  let f (u : SeparatedWord C) (y : T.Character) := signature T y u
  let v := moveWord w k
  let g (y : T.Character) := f v y - f w y
  have fc (u) : Continuous (f u) := continuousSignature r _
  have gc : Continuous g := (fc v).sub (fc w)
  have ci (u z) : Integrable (fun y => star (f u y) * f z y) T.phaseMeasure := ((fc u).star.mul (fc z)).integrable_of_hasCompactSupport
    (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  have zero (u : SeparatedWord C) :
      (∫ y, star (f u y) * g y ∂T.phaseMeasure) = 0 := by
    simp only [g,mul_sub]
    rw [integral_sub (ci u v) (ci u w)]
    exact sub_eq_zero.mpr (moveMoment law u w k)
  have hi (u) : Integrable (fun y => star (f u y) * g y) T.phaseMeasure := ((fc u).star.mul gc).integrable_of_hasCompactSupport
    (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  have eq : (∫ y, Complex.normSq (g y) ∂T.phaseMeasure) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have e (y) : ((Complex.normSq (g y) : ℝ) : ℂ) =
        star (f v y) * g y - star (f w y) * g y := by
      rw [← sub_mul,← star_sub,Complex.star_def,mul_comm]
      exact (Complex.mul_conj _).symm
    simp only [e]
    rw [integral_sub (hi v) (hi w),zero,zero,sub_self,Complex.ofReal_zero]
  have nc := Complex.continuous_normSq.comp gc
  have ni := nc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
    (HasCompactSupport.of_compactSpace _)
  suffices Complex.normSq (g x) = 0 from sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
  by_contra bad
  exact (integral_pos_of_integrable_nonneg_nonzero nc ni
    (fun _ => Complex.normSq_nonneg _) bad).ne' eq

theorem positiveSeparate (r : T.Reconstructed) (law : Law D T) :
    Function.Injective (fun x => fun A : PositiveWord C => signature T x A.w) := by
  intro x y e
  apply law.separates
  funext w
  have good : ∀ᶠ k : ℕ in atTop, ∀ p ∈ w.val.map Prod.fst, 0 < p timeAxis + k := by
    apply (Filter.eventually_all_finite (w.val.map Prod.fst).finite_toSet).mpr
    intro p _
    obtain ⟨n,hn⟩ := exists_nat_gt (-p timeAxis)
    filter_upwards [eventually_ge_atTop n] with k hk
    have le : (n:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨k,hk⟩ := good.exists
  have pos : ∀ p ∈ (moveWord w k).val.map Prod.fst, 0 < p timeAxis := by
    have key : (moveWord w k).val.map Prod.fst =
        (w.val.map Prod.fst).map (advance k) := by simp only [moveWord,List.map_map];rfl
    rw [key]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa [advance] using hk q hq
  rw [← moveSignature r law w k x,← moveSignature r law w k y]
  exact congrFun e (⟨moveWord w k,pos⟩ : PositiveWord C)
#print axioms positiveSeparate
end SpectralTransfer

end

-- Tail.lean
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

end

-- Continuum.lean
noncomputable section




open YangMills YangMills.Wilson
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {A : ι → PositiveWord C} {h δ : ℝ}

def LocalInput (T : Hierarchy C) (D : WilsonData R C) (A : ι → PositiveWord C) :=
  ∀ P : Reconstruction.Phases T, Nonempty (LaplaceData P D A)

theorem continuumTransfer {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (analytic : LocalInput T D A) (hh : 0 < h) (mix : MixedDecayBound T D A h δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := analytic P
  exact physicalTransfer c.reconstruction L hh mix

theorem runTransfer {run : Construction G} (rc : run.Realizes R)
    (p : ℕ → ℕ) (hp : StrictMono p) (B : ι → PositiveWord run.family)
    (hh : 0 < h) :
    ∃ lattice : WilsonData R run.family,
      let T := (run.refine p hp).hierarchy
      LocalInput T lattice B → MixedDecayBound T lattice B h δ →
        SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨_,lattice,values,_,limits⟩ := rc
  exact ⟨lattice,fun analytic mix => continuumTransfer (limits p hp) analytic hh mix⟩
#print axioms continuumTransfer
#print axioms runTransfer
end SpectralTransfer

end

-- Window.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer

/-- A finite linear combination of forward shifts. At step k the largest
    shift is 2^k r. The same polynomial is applied on both sides of a pairing. -/
def packet (r δ : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F, u => Real.exp (r*δ) * F (u+r)
  | k+1, F, u => 2*packet r δ k (packet r δ k F) u - F u

theorem packetLocal {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) (k : ℕ)
    (F G : ℝ → ℝ) (u : ℝ)
    (eq : ∀ v, u ≤ v → v ≤ u+2^k*r → F v = G v) :
    packet r δ k F u = packet r δ k G u := by
  induction k generalizing F G u with
  | zero =>
    simp only [packet]
    rw [eq _ (by linarith : u ≤ u+r) (by simp)]
  | succ k ih =>
    rw [packet,packet,eq u le_rfl (by exact le_add_of_nonneg_right (by positivity))]
    congr 2
    apply ih
    intro v hv hle
    apply ih
    intro w hw hwe
    apply eq w (hv.trans hw)
    rw [pow_succ]
    linarith

def boost : ℕ → ℝ → ℝ
  | 0, y => y
  | k+1, y => 2*(boost k y)^2 - 1

theorem boostLow (k : ℕ) {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) :
    (boost k y)^2 ≤ 1 := by
  induction k with
  | zero => exact pow_le_one₀ lo hi
  | succ k ih =>
    rw [boost]
    nlinarith [mul_nonneg (sq_nonneg (boost k y)) (sub_nonneg.mpr ih)]

theorem boostHigh (k : ℕ) {y : ℝ} (_hi : 1 ≤ y) :
    1 + (2:ℝ)^k * 2^k * (y-1) ≤ boost k y := by
  induction k with
  | zero => simp [boost]
  | succ k ih =>
    rw [boost,pow_succ]
    nlinarith [sq_nonneg (boost k y - 1)]

def gain (r δ : ℝ) (k : ℕ) (p : Spacetime) :=
  boost k (Real.exp (r * (δ - max (time p) 0)))

theorem packetPoint {t u d c δ : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hc : 0 < c) (k : ℕ) (big : c^2*t ≤ 2^k*d) (p : Spacetime) :
    c*((heat t p - Real.exp (-δ*t))*heat u p) ≤
      (heat t p - Real.exp (-δ*t))*(gain (d/2^k) δ k p)^2 + 2 := by
  let E := max (time p) 0
  let r := d/2^k
  let b := Real.exp (-δ*t)
  let z := heat t p - b
  let y := Real.exp (r*(δ-E))
  have hr : 0 < r := by unfold r;positivity
  have ep : 0 ≤ E := le_max_right _ _
  have ht0 := heatRange ht.le p
  have hu0 := heatRange hu p
  change c*(z*heat u p) ≤ z*(boost k y)^2+2
  rcases le_total E δ with h|h
  · have hz : 0 ≤ z := sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      change -δ*t ≤ -t*E
      nlinarith))
    have bound : z ≤ t*(δ-E) := by
      have aux := Real.add_one_le_exp (-t*(δ-E))
      have ex : heat t p * Real.exp (-t*(δ-E)) = b := by
        unfold heat b
        rw [← Real.exp_add]
        congr 1
        unfold E
        ring
      have le := mul_le_mul_of_nonneg_left aux ht0.1
      rw [ex] at le
      unfold z
      nlinarith [mul_nonneg (sub_nonneg.mpr ht0.2) (mul_nonneg ht.le (sub_nonneg.mpr h))]
    have hy : 1 ≤ y := Real.one_le_exp_iff.mpr (mul_nonneg hr.le (sub_nonneg.mpr h))
    have amp : c^2*z ≤ boost k y := by
      have a := Real.add_one_le_exp (r*(δ-E))
      change _ ≤ y at a
      have eq : 2^k * (2:ℝ)^k * r = 2^k*d := by
        unfold r
        rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left bound (sq_nonneg c)
      have h2 := mul_le_mul_of_nonneg_right big (sub_nonneg.mpr h)
      have h3 := mul_le_mul_of_nonneg_left (show r*(δ-E) ≤ y-1 by linarith)
        (show 0 ≤ (2:ℝ)^k * 2^k by positivity)
      rw [← mul_assoc,eq] at h3
      nlinarith [boostHigh k hy]
    have bpos : 1 ≤ boost k y := by
      apply le_trans _ (boostHigh k hy)
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hy))
    have high : c^2*z ≤ (boost k y)^2 := amp.trans (by nlinarith)
    have low := mul_le_of_le_one_right hz hu0.2
    nlinarith [mul_le_mul_of_nonneg_left low hc.le,
      mul_le_mul_of_nonneg_left high hz, sq_nonneg (c*z-1), sq_nonneg (c*z)]
  · have hz : z ≤ 0 := sub_nonpos.mpr (Real.exp_le_exp.mpr (by
      change -t*E ≤ -δ*t
      nlinarith))
    have bnd : b ≤ 1 := by
      by_cases hd' : 0 ≤ δ
      · exact Real.exp_le_one_iff.mpr (by nlinarith)
      · exact False.elim (hd' (by linarith))
    have hy : y ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h))
    have left := mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonpos_of_nonneg hz hu0.1)
    have right := mul_le_mul_of_nonpos_left (boostLow k (Real.exp_pos _).le hy) hz
    have lower : -1 ≤ z := by unfold z; linarith
    linarith
#print axioms packetPoint
end SpectralTransfer

end

-- Packet.lean
noncomputable section



open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer

def Moment (μ : Measure Spacetime) (F : ℝ → ℝ) (m : Spacetime → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Integrable (fun p => heat t p * m p) μ ∧
    F t = ∫ p, heat t p * m p ∂μ

theorem packetMoment {μ : Measure Spacetime} {r : ℝ} (hr : 0 ≤ r)
    (δ : ℝ) (k : ℕ) {F : ℝ → ℝ} {m : Spacetime → ℝ} (hf : Moment μ F m) :
    Moment μ (packet r δ k F) (fun p => gain r δ k p * m p) := by
  induction k generalizing F m with
  | zero =>
    intro t ht
    obtain ⟨hi,he⟩ := hf _ (add_nonneg ht hr)
    have aux : (fun p => heat t p * (gain r δ 0 p * m p)) =
        fun p => Real.exp (r*δ) * (heat (t+r) p * m p) := by
      funext p
      have eg : gain r δ 0 p = Real.exp (r*δ) * heat r p := by
        unfold gain heat
        rw [boost,← Real.exp_add]
        congr 1
        ring
      rw [eg,heatAdd]
      ring
    rw [aux]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,packet,he]
  | succ k ih =>
    intro t ht
    obtain ⟨hi,he⟩ := ih (ih hf) t ht
    obtain ⟨hi',he'⟩ := hf t ht
    have aux : (fun p => heat t p * (gain r δ (k+1) p * m p)) =
        fun p => 2 * (heat t p * (gain r δ k p * (gain r δ k p * m p))) -
          heat t p * m p := by
      funext p
      unfold gain
      rw [boost]
      ring
    rw [aux]
    refine ⟨(hi.const_mul _).sub hi',?_⟩
    rw [integral_sub (hi.const_mul _) hi',integral_const_mul,packet,he,he']

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

theorem scaleReading {f : Option T.Character → ℝ} (c : ℝ) (hf : Reading T f) :
    Reading T (fun x => c*f x) := by
  induction hf with
  | atom a p hp z =>
    simpa only [mul_assoc,Complex.re_ofReal_mul] using Reading.atom (T := T) a p hp ((c:ℂ)*z)
  | add _ _ hu hv =>
    simp only [mul_add]
    exact .add hu hv

theorem packetReading {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) (k : ℕ)
    {F : Option T.Character → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Reading T (fun x => F x t)) (t : ℝ) (ht : 0 ≤ t) :
    Reading T (fun x => packet r δ k (F x) t) := by
  induction k generalizing F t with
  | zero => exact scaleReading _ (hf _ (add_nonneg ht hr))
  | succ k ih =>
    have g := ih (F := fun x => packet r δ k (F x)) (ih hf) t ht
    simpa only [packet,neg_one_mul,sub_eq_add_neg] using
      Reading.add (scaleReading 2 g) (scaleReading (-1) (hf t ht))

def tested (r δ : ℝ) (k : ℕ) (F : ℝ → ℝ) := packet r δ k (packet r δ k F)

theorem testedReading {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) (k : ℕ)
    {F : Option T.Character → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Reading T (fun x => F x t)) (t : ℝ) (ht : 0 ≤ t) :
    Reading T (fun x => tested r δ k (F x) t) :=
  packetReading hr δ k (F := fun x => packet r δ k (F x))
    (packetReading hr δ k hf) t ht

theorem integratedPacket {μ : Measure Spacetime} {t u d c δ : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hc : 0 < c) (k : ℕ) (big : c^2*t ≤ 2^k*d)
    {F : ℝ → ℝ} {m : Spacetime → ℝ} (hf : Moment μ F m) (hm : ∀ p, 0 ≤ m p) :
    c*(F (t+u) - Real.exp (-δ*t)*F u) ≤
      tested (d/2^k) δ k F t - Real.exp (-δ*t)*tested (d/2^k) δ k F 0 + 2*F 0 := by
  have hr : 0 ≤ d/2^k := by positivity
  have hq := packetMoment hr δ k (packetMoment hr δ k hf)
  let b := Real.exp (-δ*t)
  let W (p) := gain (d/2^k) δ k p * (gain (d/2^k) δ k p * m p)
  have h1 := (hf (t+u) (add_nonneg ht.le hu)).1
  have h2 := (hf u hu).1
  have h3 := (hq t ht.le).1
  have h4 := (hq 0 le_rfl).1
  have h5 := (hf 0 le_rfl).1
  have h6 : Integrable (fun p => heat t p * W p - b*(heat 0 p * W p)) μ :=
    h3.sub (h4.const_mul b)
  have h7 : Integrable (fun p => heat (t+u) p*m p - b*(heat u p*m p)) μ :=
    h1.sub (h2.const_mul b)
  unfold tested
  rw [(hf _ (add_nonneg ht.le hu)).2, (hf _ hu).2, (hq _ ht.le).2, (hq _ le_rfl).2,
    (hf _ le_rfl).2,← integral_const_mul b,← integral_sub h1 (h2.const_mul b),
    ← integral_const_mul c,← integral_const_mul b,← integral_sub h3 (h4.const_mul b),
    ← integral_const_mul (2:ℝ),← integral_add h6 (h5.const_mul _)]
  apply integral_mono (h7.const_mul _) (h6.add (h5.const_mul _))
  intro p
  have e := mul_le_mul_of_nonneg_right (packetPoint ht hu hd hδ hc k big p) (hm p)
  simp only [Pi.add_apply,heatAdd,show heat 0 p = 1 by simp [heat],W,b]
  linarith only [e]
#print axioms integratedPacket
end SpectralTransfer

end

-- Normalized.lean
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

end

-- FiniteWindow.lean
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

end

-- Raw.lean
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

end

-- Orbit.lean
noncomputable section





open MeasureTheory YangMills Filter Topology ProbabilityTheory
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem diagTranslate (w0 : Q.W0) (v : H.carrier) (y : Spacetime) :
    Q.energyMomentum.diagonal (Q.translations.operator y v) = Q.energyMomentum.diagonal v := by
  let U := Q.translations
  let L : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(U.operator y).toLinearMap, U.unitary y⟩
  apply Measure.ext_of_charFun
  funext z
  rw [w0.spectralRepresentation,w0.spectralRepresentation]
  have e : Q.translations.operator z (Q.translations.operator y v) =
      Q.translations.operator y (Q.translations.operator z v) := by
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
      Q.translations.add,Q.translations.add,add_comm]
  rw [e]
  exact L.inner_map_map _ _

theorem diagProjection (E : EnergyMomentumMeasure H) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) :
    E.diagonal (E.projection B v) = (E.diagonal v).restrict B := by
  ext A ha
  rw [Measure.restrict_apply ha]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (E.diagonal (E.projection B v)).real A = (E.diagonal v).real (A ∩ B)
  apply Complex.ofReal_injective
  rw [E.diagonalIdentity ha,E.diagonalIdentity (ha.inter hb)]
  have e := ContinuousLinearMap.adjoint_inner_left (E.projection B)
    (E.projection (A ∩ B) v) v
  rw [E.selfAdjoint hb,← ContinuousLinearMap.comp_apply,
    E.intersection hb (ha.inter hb),show B ∩ (A ∩ B) = A ∩ B by ext; simp] at e
  rw [← ContinuousLinearMap.comp_apply,E.intersection ha hb]
  exact e

theorem projectedChar (w0 : Q.W0) {B : Set Spacetime}
    (hb : MeasurableSet B) (v : H.carrier) (y : Spacetime) :
    inner ℂ (Q.energyMomentum.projection B v) (Q.translations.operator y v) =
      charFun ((Q.energyMomentum.diagonal v).restrict B) y := by
  let E := Q.energyMomentum
  let P := E.projection B
  let U := Q.translations.operator y
  have hn : E.diagonal (v-P v) B = 0 := by
    apply (nullProjection E hb _).mpr
    unfold P
    rw [map_sub,← ContinuousLinearMap.comp_apply,E.intersection hb hb,Set.inter_self,sub_self]
  have hk : P (U (v-P v)) = 0 := by
    apply (nullProjection E hb _).mp
    rw [diagTranslate w0]
    exact hn
  have z := ContinuousLinearMap.adjoint_inner_left P (U (v-P v)) v
  have he : ContinuousLinearMap.adjoint P = P := E.selfAdjoint hb
  rw [he,hk,inner_zero_right,map_sub,inner_sub_right,sub_eq_zero] at z
  rw [← diagProjection Q.energyMomentum hb v,w0.spectralRepresentation]
  exact z

def slab (n : ℕ) := {p : Spacetime | |time p| ≤ (n:ℝ)}
theorem timeCont : Continuous time := by unfold time; fun_prop
theorem slabMeas (n : ℕ) : MeasurableSet (slab n) :=
  (isClosed_le timeCont.abs continuous_const).measurableSet
theorem slabMono : Monotone slab :=
  fun _ _ h _ hp => le_trans hp (Nat.cast_le (α := ℝ) |>.mpr h)
theorem slabAll : (⋃ n, slab n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨n,hn⟩ := exists_nat_gt |time p|
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

theorem slabMGF (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ z, AnalyticAt ℂ (complexMGF time (μ.restrict (slab n))) z := by
  have h : integrableExpSet time (μ.restrict (slab n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun p => Real.exp (t * time p)) (μ.restrict (slab n))
    refine (integrable_const (μ := μ.restrict (slab n)) (Real.exp (|t| * n))).mono'
      (Real.continuous_exp.comp (continuous_const.mul timeCont)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := μ) (slabMeas n)] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  intro z
  apply analyticAt_complexMGF
  simp [h]

def pureTime (a : ℝ) : Spacetime := EuclideanSpace.single timeAxis a

theorem imaginaryAxis (f g : ℂ → ℂ) {U : Set ℂ} (hU : IsPreconnected U)
    (ho : (0:ℂ) ∈ U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (eq : ∀ a : ℝ, f (a*Complex.I) = g (a*Complex.I)) :
    Set.EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hU ho
  have lim : Tendsto (fun a : ℝ => (a:ℂ)*Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0)).tendsto.mul_const Complex.I
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simp at ha ⊢
      exact ha
  exact lim.frequently (Frequently.of_forall eq)

structure Orbit (Q : WightmanTheory H Λ) (v : H.carrier) where
  U : Set ℂ
  connected : IsPreconnected U
  contains : ∀ t : ℝ, 0 ≤ t → ((-t:ℝ):ℂ) ∈ U
  V : ℂ → H.carrier
  analytic : ∀ w : H.carrier, AnalyticOnNhd ℂ (fun z => inner ℂ w (V z)) U
  realTime : ∀ a : ℝ, V (a*Complex.I) = Q.translations.operator (pureTime a) v

theorem orbitCutMember (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v) (n : ℕ)
    {t : ℝ} (ht : (t:ℂ) ∈ o.U) :
    (inner ℂ (Q.energyMomentum.projection (slab n) v) (o.V t)).re =
      ∫ p in slab n, Real.exp (t*time p) ∂Q.energyMomentum.diagonal v := by
  let μ := Q.energyMomentum.diagonal v
  have key := imaginaryAxis _ (complexMGF time (μ.restrict (slab n))) o.connected
    (by simpa using o.contains 0 le_rfl) (o.analytic (Q.energyMomentum.projection (slab n) v))
    (fun z _ => slabMGF μ n z) (by
      intro a
      rw [o.realTime, projectedChar w0 (slabMeas n),charFun_apply]
      unfold complexMGF
      apply integral_congr_ae
      filter_upwards with p
      simp [pureTime,EuclideanSpace.inner_single_right,time]
      ring_nf)
  have e := congrArg Complex.re (key ht)
  rw [re_complexMGF_ofReal] at e
  exact e

theorem orbitCut (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ (Q.energyMomentum.projection (slab n) v) (o.V (-t:ℝ))).re =
      ∫ p in slab n, Real.exp (-t*time p) ∂Q.energyMomentum.diagonal v :=
  orbitCutMember w0 o n (o.contains t ht)
#print axioms orbitCut

theorem slabLimit (E : EnergyMomentumMeasure H) (v : H.carrier) :
    Tendsto (fun n => E.projection (slab n) v) atTop (𝓝 v) := by
  let μ := E.diagonal v
  have ht := tendsto_setIntegral_of_monotone slabMeas slabMono
    ((integrable_const (μ := μ) (1:ℝ)).integrableOn (s := ⋃ n, slab n))
  simp only [slabAll,setIntegral_const, smul_eq_mul, mul_one] at ht
  have total : μ.real Set.univ = ‖v‖^2 := by
    have eq := E.diagonalIdentity MeasurableSet.univ v
    rw [E.univ,ContinuousLinearMap.id_apply] at eq
    exact (congrArg Complex.re eq).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have e (n : ℕ) : ‖E.projection (slab n) v - v‖^2 =
      μ.real Set.univ - μ.real (slab n) := by
    have h := E.diagonalIdentity (slabMeas n) v
    have z := E.diagonalIdentity MeasurableSet.univ (E.projection (slab n) v)
    rw [E.univ,ContinuousLinearMap.id_apply,diagProjection E (slabMeas n),
      Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at z
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),← h,← inner_self_eq_norm_sq (𝕜 := ℂ)
      (E.projection (slab n) v)]
    change ‖v‖^2 - 2 * (↑(μ.real (slab n)) : ℂ).re +
      (inner ℂ (E.projection (slab n) v) (E.projection (slab n) v)).re = _
    rw [← z,Complex.ofReal_re,Complex.ofReal_re,total]
    unfold Measure.real μ
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun n => ‖E.projection (slab n) v - v‖^2) atTop (𝓝 0) := by
    simp only [e]
    simpa using ht.const_sub (μ.real Set.univ)
  simpa using lim.sqrt

theorem orbitLaplace (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ v (o.V (-t:ℝ))).re = ∫ p, heat t p ∂Q.energyMomentum.diagonal v := by
  let μ := Q.energyMomentum.diagonal v
  have lim := (Complex.continuous_re.tendsto _).comp
    ((slabLimit Q.energyMomentum v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := o.V (-t:ℝ))))
  have aux : Integrable (fun p => Real.exp (-t*time p)) μ := by
    apply (heatInt μ ht).congr
    filter_upwards [coneSupport w0 v] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  have rhs := tendsto_setIntegral_of_monotone slabMeas slabMono
    (aux.integrableOn (s := ⋃ n,slab n))
  rw [slabAll,setIntegral_univ] at rhs
  have eq : (∫ p, heat t p ∂μ) = ∫ p, Real.exp (-t*time p) ∂μ := by
    apply integral_congr_ae
    filter_upwards [coneSupport w0 v] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  rw [eq]
  exact tendsto_nhds_unique (lim.congr' (Eventually.of_forall (fun n => orbitCut w0 o n ht))) rhs
#print axioms orbitLaplace
end SpectralTransfer

end

-- Tube.lean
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

end

-- Verified.lean
noncomputable section





open YangMills YangMills.Wilson
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {A : ι → PositiveWord C} {h t δ : ℝ}

/-- The outstanding contour construction for the chosen local family. -/
def AnalyticInput (T : Hierarchy C) (D : WilsonData R C) (A : ι → PositiveWord C) :=
  ∀ P : Reconstruction.Phases T, Nonempty (TubeInput P D A)

theorem analyticLocal (a : AnalyticInput T D A) : LocalInput T D A := by
  intro P
  obtain ⟨L⟩ := a P
  exact ⟨L.laplace⟩

theorem continuumDecay {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (a : AnalyticInput T D A) (hh : 0 < h) (hd : 0 < δ)
    (mixed : MixedTail T D A h δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := a P
  exact tubeTransfer c.reconstruction L hh hd mixed

theorem continuumWindow {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T)
    (a : AnalyticInput T D A) (hh : 0 < h) (ht : 0 < t) (hd : 0 ≤ δ)
    (mixed : LocalBound T D A h t δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  obtain ⟨L⟩ := a P
  exact localTransfer c.reconstruction L.laplace hh ht hd mixed
#print axioms continuumDecay
#print axioms continuumWindow
end SpectralTransfer

end

-- Contour.lean
noncomputable section





open MeasureTheory YangMills YangMills.Reconstruction Filter Topology Metric
open scoped Classical
namespace SpectralTransfer

/-- Cauchy's estimate turns local domination of holomorphic slices into a
    derivative bound. Only measurability in the variable of integration is needed. -/
theorem analyticIntegral {X : Type} [MeasurableSpace X] (μ : Measure X)
    {U : Set ℂ} (ho : IsOpen U) (F : ℂ → X → ℂ)
    (meas : ∀ z ∈ U, Measurable (F z))
    (hol : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (dom : ∀ z ∈ U, ∃ b : X → ℝ, Integrable b μ ∧
      ∀ᶠ w in 𝓝 z, ∀ x, ‖F w x‖ ≤ b x) :
    AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  obtain ⟨b,hb,bb⟩ := dom z hz
  have hz' := ho.mem_nhds hz
  obtain ⟨R,hR,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem hz' bb)
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  let df (w : ℂ) (x : X) := deriv (fun a => F a x) w
  have incl (w : ℂ) (hw : w ∈ Metric.ball z r) :
      closedBall w r ⊆ U ∩ {a | ∀ x, ‖F a x‖ ≤ b x} := by
    intro y hy
    apply ball
    rw [mem_ball]
    rw [mem_ball] at hw
    rw [mem_closedBall] at hy
    unfold r at *
    linarith [dist_triangle y w z]
  have meas' : Measurable (df z) := by
    let f (w : ℂ) (x : X) := if w ∈ U then F w x else 0
    have fm (w) : Measurable (f w) := by
      unfold f
      by_cases hw : w ∈ U
      · simpa [hw] using meas w hw
      · simp [hw]
    apply measurable_of_tendsto_metrizable' (f := fun t : ℂ =>
      fun x => t⁻¹ * (f (z+t) x - F z x)) (𝓝[≠] 0)
    · intro t
      exact measurable_const.mul ((fm _).sub (meas z hz))
    rw [tendsto_pi_nhds]
    intro x
    have e := ((hol x).differentiableAt hz').hasDerivAt.tendsto_slope_zero
    apply e.congr'
    have lim : Tendsto (fun t : ℂ => z+t) (𝓝[≠] 0) (𝓝 z) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0:ℂ)}ᶜ) (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_add z
    filter_upwards [lim.eventually hz'] with y hy
    simp [f,show z+y ∈ U from hy]
  have bi : Integrable (F z) μ := hb.mono' (meas z hz).aestronglyMeasurable
    (Eventually.of_forall bb.self_of_nhds)
  have bound (x : X) (w) (hw : w ∈ Metric.ball z r) : ‖df w x‖ ≤ b x / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      apply (hol x).mono
      rw [closure_ball _ hr.ne']
      exact fun y h => (incl w hw h).1
    · exact fun y hy => (incl w hw (sphere_subset_closedBall hy)).2 x
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := df) (Metric.ball_mem_nhds z hr)
    (Eventually.mono (show ∀ᶠ w in 𝓝 z, w ∈ U from hz') fun a ha => (meas a ha).aestronglyMeasurable) bi meas'.aestronglyMeasurable
    (Eventually.of_forall bound) (hb.div_const r)
    (Eventually.of_forall fun x w hw =>
      ((hol x).differentiableAt (ho.mem_nhds ((incl w hw (mem_closedBall_self hr.le)).1))).hasDerivAt)
  exact der.2.differentiableAt.differentiableWithinAt
#print axioms analyticIntegral

def upper := {z : ℂ | 0 < z.im}
theorem upperOpen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
theorem upperConn : IsPreconnected upper := by
  have h : Convex ℝ upper := by
    intro x hx y hy a b ha hb e
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    rcases ha.eq_or_lt with ha|ha
    · have : b = 1 := by linarith
      rw [← ha,this,zero_mul,one_mul,zero_add]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  exact h.isPreconnected

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

def lineSite (h : Fin n → ℝ) (z : ℂ) (p : Points n) : Hierarchy.ComplexTimes n :=
  fun j => time (p j) + z * (h j : ℂ)
def lineWave (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (z : ℂ) (p : Points n) :=
  S.wave n (lineSite h z p) (Hierarchy.spatialPoints p) l

theorem inside {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper)
    (p : Points n) : lineSite h z p ∈ Hierarchy.orderedTube n := by
  intro i j hij
  simp [lineSite]
  exact mul_lt_mul_of_pos_left (hh hij) hz

theorem lineCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper) :
    Continuous (lineWave S l h z) := by
  apply (S.continuous n l).comp_continuous
    (f := fun p : Points n => (lineSite h z p, Hierarchy.spatialPoints p))
  · unfold lineSite Hierarchy.spatialPoints spatial time
    fun_prop
  · exact fun p => ⟨inside hh hz p,Set.mem_univ _⟩

theorem lineHol (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) (p : Points n) :
    DifferentiableOn ℂ (fun z => lineWave S l h z p) upper := by
  apply (S.holomorphic n l (Hierarchy.spatialPoints p)).comp
    (f := fun z => lineSite h z p)
  · unfold lineSite; fun_prop
  · exact fun _ hz => inside hh hz p

def slide (h : Fin n → ℝ) (a : ℝ) : Points n :=
  WithLp.toLp 2 fun j => pureTime (a*h j)

theorem shifted (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (z : ℂ) (a : ℝ) (p : Points n) :
    lineWave S l h (z+a) p = lineWave S l h z (p + slide h a) := by
  have t : lineSite h (z+a) p = lineSite h z (p + slide h a) := by
    funext i
    simp [lineSite,time,slide,pureTime]
    ring
  have s : Hierarchy.spatialPoints p = Hierarchy.spatialPoints (p + slide h a) := by
    funext i
    ext j
    have ne : j.castSucc ≠ timeAxis := Fin.castSucc_ne_last j
    simp [Hierarchy.spatialPoints,spatial,slide,pureTime]
  unfold lineWave
  rw [t,s]

theorem onSlice (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (r : ℝ) (p : Points n) :
    lineWave S l h (r*Complex.I) p =
    S.wave n (Hierarchy.complexShift r h p) (Hierarchy.spatialPoints p) l := by
  unfold lineWave
  congr 2
  funext i
  simp [lineSite,Hierarchy.complexShift]
  ring

theorem lineBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in 𝓝 z, ∀ p, ‖lineWave S l h w p‖ ≤ B := by
  obtain ⟨m,K,hk,Hb⟩ := S.sliceGrowth n l
  have he : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Set.Ioc (0:ℝ) 1 ∧
      ∀ i j : Fin n, i < j → g ≤ z.im/2 * (h j-h i) := by
    apply Eventually.and
    · exact Ioc_mem_nhdsGT zero_lt_one
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i < j
    · have p : 0 < z.im/2 * (h j - h i) :=
        mul_pos (half_pos (show 0 < z.im from hz)) (sub_pos.mpr (hh hij))
      filter_upwards [Ioc_mem_nhdsGT p] with a ha
      exact fun _ => ha.2
    exact Eventually.of_forall fun _ hab => (hij hab).elim
  obtain ⟨g,hg,small⟩ := he.exists
  refine ⟨K*g⁻¹^m, mul_nonneg hk (pow_nonneg (inv_nonneg.mpr hg.1.le) _),?_⟩
  have pos : 0 < z.im := hz
  filter_upwards [Complex.continuous_im.continuousAt
    (lt_mem_nhds (show z.im/2 < z.im by linarith))] with w hw
  intro p
  have g' := Hb (fun i => w.im*h i) g hg (by
    intro i j hij
    change z.im/2 < w.im at hw
    exact (small i j hij).trans (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr (hh hij).le))) (p + slide h w.re)
  have s : (w.im:ℂ)*Complex.I + (w.re:ℂ) = w := by rw [add_comm,Complex.re_add_im]
  have e : Hierarchy.complexShift w.im h (p + slide h w.re) =
      Hierarchy.complexShift 1 (fun i => w.im*h i) (p + slide h w.re) := by
    funext i; simp [Hierarchy.complexShift]
  rw [← s,shifted,onSlice,e]
  exact g'
#print axioms lineBound
end SpectralTransfer

end

-- Shift.lean
noncomputable section



open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

/-- A test translated along the complex time line through h. Only the final
    translate is required to carry the Schwartz structure. -/
structure Sliding (h : Fin n → ℝ) (f : JointTest n) where
  g : ℂ → Points n → ℂ
  measurable : ∀ z, Measurable (g z)
  entire : ∀ p, Differentiable ℂ (fun z => g z p)
  localBound : ∀ z, ∃ b : Points n → ℝ, Integrable b ∧
    ∀ᶠ w in 𝓝 z, ∀ p, ‖g w p‖ ≤ b p
  realShift : ∀ (a : ℝ) p, g a (p + slide h a) = g 0 p
  finalShift : ∀ p, g Complex.I p = f p

variable {h : Fin n → ℝ} {f : JointTest n}
    (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (b : Sliding h f)

def convolution (z : ℂ) :=
  ∫ p, lineWave S l h z p * b.g 0 p

include hh in
theorem convHol : AnalyticOnNhd ℂ (convolution S l b) upper := by
  obtain ⟨g,hg,hg'⟩ := b.localBound 0
  apply analyticIntegral volume upperOpen (fun z p => lineWave S l h z p * b.g 0 p)
  · intro z hz
    exact (lineCont S l hh hz).measurable.mul (b.measurable _)
  · intro p
    exact (lineHol S l hh p).mul_const _
  · intro z hz
    obtain ⟨B,hB,bound⟩ := lineBound S l hh hz
    refine ⟨fun p => B*g p,hg.const_mul _,?_⟩
    filter_upwards [bound] with w hw
    intro p
    rw [norm_mul]
    exact mul_le_mul (hw p) (hg'.self_of_nhds p) (norm_nonneg _) hB

include hh in
theorem shiftedHol {a : ℂ} (ha : a ∈ upper) :
    AnalyticOnNhd ℂ (fun z => ∫ p, lineWave S l h a p * b.g (z-a) p) upper := by
  obtain ⟨B,hB,bound⟩ := lineBound S l hh ha
  apply analyticIntegral volume upperOpen (fun z p => lineWave S l h a p * b.g (z-a) p)
  · intro z _
    exact (lineCont S l hh ha).measurable.mul (b.measurable _)
  · intro p
    exact (((b.entire p).comp (differentiable_id.sub_const a)).const_mul _).differentiableOn
  · intro z _
    obtain ⟨g,hg,hg'⟩ := b.localBound (z-a)
    refine ⟨fun p => B*g p,hg.const_mul _,?_⟩
    have lim : Tendsto (fun w : ℂ => w-a) (𝓝 z) (𝓝 (z-a)) :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [lim.eventually hg'] with w hw
    intro p
    rw [norm_mul]
    exact mul_le_mul (bound.self_of_nhds p) (hw p) (norm_nonneg _) hB

include hh in
theorem convShift {a z : ℂ} (ha : a ∈ upper) (hz : z ∈ upper) :
    convolution S l b z = ∫ p, lineWave S l h a p * b.g (z-a) p := by
  apply (convHol S l hh b).eqOn_of_preconnected_of_frequently_eq
    (shiftedHol S l hh b ha) upperConn ha _ hz
  have lim : Tendsto (fun u : ℝ => a+u) (𝓝[≠] 0) (𝓝[≠] a) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0)).tendsto.const_add a
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  apply lim.frequently
  apply Frequently.of_forall
  intro u
  rw [add_sub_cancel_left,← integral_add_right_eq_self _ (slide h u)]
  unfold convolution
  apply integral_congr_ae
  filter_upwards with p
  rw [shifted,b.realShift]

include hh in
theorem fixedTestShift :
    S.surface n l f = ∫ p, lineWave S l h Complex.I p * b.g 0 p := by
  have hi : Complex.I ∈ upper := by simp [upper]
  have lim : Tendsto (fun r : ℝ => r*Complex.I + Complex.I)
      (𝓝[>] 0) (𝓝 Complex.I) := by
    simpa using ((Complex.continuous_ofReal.continuousWithinAt
        (s := Set.Ioi 0) (x := 0)).tendsto.mul_const Complex.I).add_const Complex.I
  have hlim := ((convHol S l hh b Complex.I hi).continuousAt.tendsto).comp lim
  apply tendsto_nhds_unique (S.boundary n l h hh f)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  have ha : (r:ℂ)*Complex.I ∈ upper := by simp [upper,pos]
  have hz : (r:ℂ)*Complex.I+Complex.I ∈ upper := by
    simp [upper];linarith
  change convolution S l b ((r:ℂ)*Complex.I+Complex.I) = _
  rw [convShift S l hh b ha hz,add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards with p
  rw [onSlice,b.finalShift]
#print axioms fixedTestShift
end SpectralTransfer

end

-- Gaussian.lean
noncomputable section






open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ContDiff
namespace SpectralTransfer
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tempDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (fderiv ℝ g) := by
  refine ⟨(contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (∞+1) g from hg.1)).2.2,?_⟩
  intro n
  simpa only [norm_iteratedFDeriv_fderiv] using hg.2 (n+1)

theorem weightedDecay (q : E → ℂ) (hq : Function.HasTemperateGrowth q)
    (rapid : ∀ n : ℕ, ∃ B : ℝ, ∀ x, (1+‖x‖)^n * Real.exp (q x).re ≤ B)
    (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : E → F) (hg : Function.HasTemperateGrowth g) (k : ℕ) :
    ∃ B : ℝ, ∀ x, ‖x‖^k *
      ‖iteratedFDeriv ℝ n (fun x => Complex.exp (q x) • g x) x‖ ≤ B := by
  induction n generalizing F with
  | zero =>
    obtain ⟨m,C,h⟩ := hg.2 0
    simp only [norm_iteratedFDeriv_zero] at h
    obtain ⟨B,hB⟩ := rapid (k+m)
    refine ⟨|C| * B,fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero,norm_smul,Complex.norm_exp]
    calc
      _ ≤ (1+‖x‖)^k * (Real.exp (q x).re * (|C| * (1+‖x‖)^m)) := by
        gcongr
        · linarith
        · exact (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = |C| * ((1+‖x‖)^(k+m) * Real.exp (q x).re) := by rw [pow_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  | succ n ih =>
    let L : ℂ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ
    let D (x : E) := fderiv ℝ g x + L.precompL E (fderiv ℝ q x) (g x)
    have hD : Function.HasTemperateGrowth D :=
      (tempDeriv hg).add ((L.precompL E).bilinear_hasTemperateGrowth (tempDeriv hq) hg)
    have eq : fderiv ℝ (fun x => Complex.exp (q x) • g x) =
        fun x => Complex.exp (q x) • D x := by
      funext x
      have h1 := (hq.1.differentiable (by simp) x).hasFDerivAt.cexp
      have h2 := (hg.1.differentiable (by simp) x).hasFDerivAt
      refine (L.hasFDerivAt_of_bilinear h1 h2).fderiv.trans ?_
      ext v
      simp [D,L,smul_add,mul_smul]
    simp only [← norm_iteratedFDeriv_fderiv,eq]
    exact ih D hD

end
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianPhase (a : ℝ) (y v : E) (z : ℂ) (p : E) : ℂ :=
  -a * ((‖p-y‖:ℂ)^2 - 2*z*(inner ℝ v (p-y):ℂ) + z^2*(‖v‖:ℂ)^2)

theorem gaussianRe (a : ℝ) (y v : E) (z : ℂ) (p : E) :
    (gaussianPhase a y v z p).re =
      -a*‖p-(y+z.re • v)‖^2 + a*z.im^2*‖v‖^2 := by
  rw [← sub_sub, norm_sub_sq_real,real_inner_smul_right,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm v]
  simp [gaussianPhase,pow_two]
  ring

theorem expQuadratic {a : ℝ} (ha : 0 < a) (y v : E) (z : ℂ) (n : ℕ) :
    ∃ B : ℝ, ∀ x, (1+‖x‖)^n * Real.exp (gaussianPhase a y v z x).re ≤ B := by
  let b := y+z.re • v
  refine ⟨Real.exp ((n:ℝ)*‖b‖ + (n:ℝ)^2/(4*a) + a*z.im^2*‖v‖^2),fun x => ?_⟩
  have le : 1+‖x‖ ≤ Real.exp ‖x‖ := by simpa [add_comm] using Real.add_one_le_exp ‖x‖
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le n)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,gaussianRe]
  have aux : (n:ℝ)*‖x-b‖ - a*‖x-b‖^2 ≤ (n:ℝ)^2/(4*a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)-2*a*‖x-b‖)]
  have tr : ‖x‖ ≤ ‖x-b‖ + ‖b‖ := by simpa using norm_add_le (x-b) b
  change (n:ℝ)*‖x‖ + (-a*‖x-b‖^2 + _) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left tr (Nat.cast_nonneg (α := ℝ) n)]

theorem tempPhase (a : ℝ) (y v : E) (z : ℂ) :
    Function.HasTemperateGrowth (gaussianPhase a y v z) := by
  have g : Function.HasTemperateGrowth (fun p : E => p-y) := by fun_prop
  have q : Function.HasTemperateGrowth (fun p : E => (‖p-y‖:ℂ)^2) := by
    simp only [← Complex.ofReal_pow]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp ((Function.hasTemperateGrowth_norm_sq E).comp g)
  have l : Function.HasTemperateGrowth (fun p : E => (inner ℝ v (p-y):ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ v).hasTemperateGrowth.comp g)
  exact (Function.HasTemperateGrowth.const _).mul
    ((q.sub ((Function.HasTemperateGrowth.const _).mul l)).add (Function.HasTemperateGrowth.const _))

def gaussianTest {a : ℝ} (ha : 0 < a) (y v : E) (z : ℂ) : SchwartzMap E ℂ where
  toFun p := Complex.exp (gaussianPhase a y v z p)
  smooth' := (tempPhase a y v z).1.cexp
  decay' k n := by
    simpa only [smul_eq_mul,mul_one] using weightedDecay _ (tempPhase a y v z)
      (expQuadratic ha y v z) n (fun _ => (1:ℂ)) (Function.HasTemperateGrowth.const _) k
#print axioms gaussianTest
end SpectralTransfer

end

-- Smearing.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} {n : ℕ}

theorem gaussianReal (a : ℝ) (y v : E) (r : ℝ) (p : E) :
    gaussianPhase a y v r p = -a * (‖p-(y+r • v)‖:ℂ)^2 := by
  rw [← sub_sub, ← Complex.ofReal_pow, norm_sub_sq_real, real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm v]
  simp [gaussianPhase]
  ring_nf; simp

theorem gaussianMajor (ha : 0 < a) (y v p : E) (z : ℂ) :
    (gaussianPhase a y v z p).re ≤
      a*‖z‖^2*‖v‖^2 + (gaussianPhase (a/2) y v 0 p).re := by
  have h : ‖p-y‖ ≤ ‖p-y-z.re • v‖ + ‖z.re • v‖ := by
    simpa using norm_add_le (p-y-z.re • v) (z.re • v)
  have m := pow_le_pow_left₀ (norm_nonneg _) h 2
  have e : ‖p-y‖^2 ≤ 2*‖p-y-z.re • v‖^2 + 2*‖z.re • v‖^2 := by
    nlinarith [sq_nonneg (‖p-y-z.re • v‖-‖z.re • v‖)]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at e
  rw [gaussianRe,gaussianRe,← sub_sub,Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.zero_re,Complex.zero_im,zero_smul,add_zero]
  nlinarith [mul_le_mul_of_nonneg_left e ha.le]

theorem shiftVector (h : Fin n → ℝ) (r : ℝ) : slide h r = r • slide h 1 := by
  ext i j
  by_cases hj : j = timeAxis <;> simp [slide,pureTime,hj]

def gaussianSliding (ha : 0 < a) (h : Fin n → ℝ) (y : Points n) :
    Sliding h (gaussianTest ha y (slide h 1) Complex.I) where
  g z p := Complex.exp (gaussianPhase a y (slide h 1) z p)
  measurable z := (gaussianTest ha y (slide h 1) z).continuous.measurable
  entire p := by unfold gaussianPhase; fun_prop
  localBound z := by
    let v := slide h 1
    let C := Real.exp (a*(‖z‖+1)^2*‖v‖^2)
    let g := gaussianTest (half_pos ha) y v 0
    refine ⟨fun p => C * ‖g p‖,g.integrable.norm.const_mul _,?_⟩
    filter_upwards [continuous_norm.continuousAt
      (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with w hw
    intro p
    change ‖w‖ < ‖z‖ + 1 at hw
    change ‖Complex.exp (gaussianPhase a y v w p)‖ ≤
      Real.exp (a*(‖z‖+1)^2*‖v‖^2) * ‖Complex.exp (gaussianPhase (a/2) y v 0 p)‖
    rw [Complex.norm_exp, Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    exact (gaussianMajor ha y v p w).trans (by gcongr)
  realShift r p := by
    rw [gaussianReal,shiftVector h r,add_sub_add_right_eq_sub]
    simp [gaussianPhase]
  finalShift _ := rfl

theorem gaussianTensor (ha : 0 < a) (y v p : Points n) (z : ℂ) :
    gaussianTest ha y v z p =
      Hierarchy.tensorTest (fun i => gaussianTest ha (y i) (v i) z) p := by
  change Complex.exp (gaussianPhase a y v z p) =
    ∏ i, Complex.exp (gaussianPhase a (y i) (v i) z (p i))
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  have normsq (u : Points n) : (‖u‖:ℂ)^2 = ∑ i, (‖u i‖:ℂ)^2 := by
    simp only [← Complex.ofReal_pow,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
      Complex.ofReal_sum]
  simp only [gaussianPhase,normsq,PiLp.inner_apply,Complex.ofReal_sum,PiLp.sub_apply,
    mul_add,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

theorem gaussianShift (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) (ha : 0 < a) (y : Points n) :
    A.fields.vacuumExpectation l (fun i => gaussianTest ha (y i) (slide h 1 i) Complex.I) =
      ∫ p, lineWave S l h Complex.I p * Complex.exp (-a * (‖p-y‖:ℂ)^2) := by
  obtain ⟨f,hf,ht⟩ := S.tensor n l (fun i => gaussianTest ha (y i) (slide h 1 i) Complex.I)
  have eq : f = gaussianTest ha y (slide h 1) Complex.I := by
    ext p
    exact (hf p).trans (gaussianTensor ha y _ p _).symm
  rw [← ht,eq,fixedTestShift S l hh (gaussianSliding ha h y)]
  apply integral_congr_ae
  filter_upwards with p
  simp [gaussianSliding,gaussianPhase]
#print axioms gaussianShift
end SpectralTransfer

end

-- Widths.lean
noncomputable section





open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

abbrev Width := {r : ℝ // 0 < r}

def rate (r : Width) := Real.pi/r.val^2
theorem ratePos (r : Width) : 0 < rate r :=
  div_pos Real.pi_pos (pow_pos r.property _)

def site (r : Width) (y : Spacetime) (h : ℝ) (z : ℂ) : TestFunction :=
  ((r.val:ℂ)^4)⁻¹ • gaussianTest (ratePos r) y (pureTime h) z

def weights (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ) (z : ℂ) (p : Points n) :=
  ∏ i, site (r i) (y i) (h i) z (p i)

def widthShift (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ)
    {f : JointTest n} (hf : ∀ p, f p = weights r y h Complex.I p) :
    Sliding h f where
  g := weights r y h
  measurable z := by
    obtain ⟨g,hg,_⟩ := S.tensor n l (fun i => site (r i) (y i) (h i) z)
    exact (show weights r y h z = g from funext fun p => (hg p).symm) ▸
      g.continuous.measurable
  entire p := by
    change Differentiable ℂ fun z => ∏ i, ((r i).val^4 : ℂ)⁻¹ *
      Complex.exp (gaussianPhase (rate (r i)) (y i) (pureTime (h i)) z (p i))
    unfold gaussianPhase
    fun_prop
  localBound z := by
    let v := fun i => pureTime (h i)
    let D := fun i => ‖(((r i).val:ℂ)^4)⁻¹‖ *
      Real.exp (rate (r i)*(‖z‖+1)^2*‖v i‖^2)
    let u := fun i => gaussianTest (half_pos (ratePos (r i))) (y i) (v i) 0
    obtain ⟨g,hg,_⟩ := S.tensor n l u
    refine ⟨fun p => (∏ i, D i) * ‖g p‖,g.integrable.norm.const_mul _,?_⟩
    filter_upwards [continuous_norm.continuousAt
      (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with w hw
    intro p
    change ‖w‖ < ‖z‖+1 at hw
    rw [hg,Hierarchy.tensorTest,weights,norm_prod,norm_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
    intro i _
    change ‖(((r i).val:ℂ)^4)⁻¹ * Complex.exp
      (gaussianPhase (rate (r i)) (y i) (v i) w (p i))‖ ≤ D i *
      ‖Complex.exp (gaussianPhase (rate (r i)/2) (y i) (v i) 0 (p i))‖
    dsimp [D]
    rw [norm_mul,mul_assoc,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.exp_le_exp]
    exact (gaussianMajor (ratePos (r i)) _ _ _ w).trans
      (by have := ratePos (r i); gcongr)
  realShift a p := by
    apply Finset.prod_congr rfl
    intro i _
    change _ * Complex.exp (gaussianPhase _ _ _ (a:ℂ) _) =
      _ * Complex.exp (gaussianPhase _ _ _ 0 _)
    rw [gaussianReal,shiftVector h a,PiLp.add_apply,PiLp.smul_apply]
    simp [slide,add_sub_add_right_eq_sub,gaussianPhase]
  finalShift p := (hf p).symm

def dilate (r : Fin n → Width) : Points n →ₗ[ℝ] Points n :=
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)).symm.toLinearEquiv
  let f := fun i => (r i).val • (LinearMap.id : Spacetime →ₗ[ℝ] Spacetime)
  e.toLinearMap ∘ₗ (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))) ∘ₗ
    e.symm.toLinearMap

theorem dilate_apply (r : Fin n → Width) (p : Points n) (i : Fin n) :
    dilate r p i = (r i).val • p i := rfl

theorem det_dilate (r : Fin n → Width) :
    (dilate r).det = ∏ i, (r i).val^4 := by
  unfold dilate
  dsimp only
  rw [LinearMap.det_conj,LinearMap.det_pi]
  simp [LinearMap.det_smul,Spacetime]

theorem det_pos (r : Fin n → Width) : 0 < (dilate r).det := by
  rw [det_dilate]
  exact Finset.prod_pos fun i _ => pow_pos (r i).property _
end SpectralTransfer

end

-- Narrow.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

def bell (p : Points n) : ℂ := Complex.exp (-Real.pi * (‖p‖:ℂ)^2)

theorem bellIntegral : (∫ p : Points n, bell p) = 1 := by
  unfold bell
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm
    (show 0 < (Real.pi:ℂ).re from Real.pi_pos),div_self (by exact_mod_cast Real.pi_ne_zero),
    Complex.one_cpow]

theorem bellIntegrable : Integrable (bell (n := n)) := by
  have eq : bell (n := n) = ⇑(gaussianTest Real.pi_pos (0 : Points n) 0 0) := by
    funext p; change _ = Complex.exp (gaussianPhase _ _ _ _ _); simp [bell,gaussianPhase]
  rw [eq]
  exact SchwartzMap.integrable _

theorem weightValue (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ) (p : Points n) :
    weights r y h 0 (dilate r p + y) = ((dilate r).det:ℂ)⁻¹ * bell p := by
  have e (i : Fin n) : site (r i) (y i) (h i) 0 ((dilate r p+y) i) =
      (((r i).val:ℂ)^4)⁻¹ * Complex.exp (-Real.pi * (‖p i‖:ℂ)^2) := by
    change _ * Complex.exp (gaussianPhase (rate (r i)) (y i) (pureTime (h i)) 0 _) = _
    congr 2
    have hr : (r i).val ≠ 0 := (r i).property.ne'
    simp [gaussianPhase,dilate_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (r i).property,rate]
    field_simp [Complex.ofReal_ne_zero.mpr hr]
  have u : (‖p‖:ℂ)^2 = ∑ i, (‖p i‖:ℂ)^2 := by
    simp only [← Complex.ofReal_pow,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
      Complex.ofReal_sum]
  simp only [weights,e,Finset.prod_mul_distrib,Finset.prod_inv_distrib,
    ← Complex.exp_sum,det_dilate,Complex.ofReal_prod,Complex.ofReal_pow,bell,u,Finset.mul_sum]

theorem changeWidths (r : Fin n → Width) (y : Points n) (h : Fin n → ℝ)
    (F : Points n → ℂ) (hc : Continuous F) :
    (∫ p, F p * weights r y h 0 p) = ∫ p, F (dilate r p+y) * bell p := by
  let g := fun p => F (p+y) * weights r y h 0 (p+y)
  have hg : Continuous g := by
    unfold g weights
    apply Continuous.mul (hc.comp (continuous_id.add continuous_const))
    exact continuous_finsetProd _ fun i _ =>
      (site (r i) (y i) (h i) 0).continuous.comp
        ((PiLp.continuous_apply 2 _ i).comp (continuous_id.add continuous_const))
  have he := integral_map (μ := volume)
    (dilate r).continuous_of_finiteDimensional.measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (det_pos r).ne',
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (det_pos r)),Complex.real_smul,Complex.ofReal_inv] at he
  rw [← integral_add_right_eq_self _ y]
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (det_pos r).ne'))
  change _ * (∫ p, g p) = _
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [g]
  rw [weightValue]
  ring

theorem siteIntegral (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (r : Fin n → Width) (y : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    A.fields.vacuumExpectation l (fun i => site (r i) (y i) (h i) Complex.I) =
    ∫ p, lineWave S l h Complex.I (dilate r p+y) * bell p := by
  obtain ⟨f,hf,ht⟩ := S.tensor n l (fun i => site (r i) (y i) (h i) Complex.I)
  rw [← ht,fixedTestShift S l hh (widthShift S l r y h hf)]
  exact changeWidths r y h _ (lineCont S l hh (by simp [upper]))

theorem narrow {α : Type} {L : Filter α} [L.IsCountablyGenerated]
    (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (r : α → Fin n → Width) (hr : ∀ i, Tendsto (fun a => (r a i).val) L (𝓝 0))
    (y : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    Tendsto (fun a => A.fields.vacuumExpectation l
      (fun i => site (r a i) (y i) (h i) Complex.I)) L (𝓝 (lineWave S l h Complex.I y)) := by
  let F := lineWave S l h Complex.I
  have hi : Complex.I ∈ upper := by simp [upper]
  have hc := lineCont S l hh hi
  obtain ⟨B,_,hb⟩ := lineBound S l hh hi
  have lim : Tendsto (fun a => ∫ p, F (dilate (r a) p+y)*bell p)
      L (𝓝 (∫ p : Points n, F y * bell p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p => B * ‖bell p‖)
    · exact Eventually.of_forall fun a =>
        (hc.comp ((dilate (r a)).continuous_of_finiteDimensional.add continuous_const)).aestronglyMeasurable.mul
          bellIntegrable.aestronglyMeasurable
    · exact Eventually.of_forall fun a => Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb.self_of_nhds _) (norm_nonneg _)
    · exact bellIntegrable.norm.const_mul B
    · filter_upwards with p
      have h0 : Tendsto (fun a => dilate (r a) p) L (𝓝 0) := by
        have e : Tendsto (fun a i => (r a i).val • p i) L (𝓝 (0 : Fin n → Spacetime)) :=
          tendsto_pi_nhds.mpr fun i => by simpa using (hr i).smul_const (p i)
        exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp e
      have hy : Tendsto (fun a => dilate (r a) p+y) L (𝓝 y) := by simpa using h0.add_const y
      exact (hc.continuousAt.tendsto.comp hy).mul_const _
  rw [integral_const_mul,bellIntegral,mul_one] at lim
  exact lim.congr' (Eventually.of_forall fun a => (siteIntegral S l (r a) y hh).symm)
#print axioms narrow
end SpectralTransfer

end

-- Sharp.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace}

theorem gramCauchy {u : ℕ → H.carrier} {c : ℂ}
    (h : Tendsto (fun n : ℕ × ℕ => inner ℂ (u n.1) (u n.2)) atTop (𝓝 c)) :
    CauchySeq u := by
  have diag : Tendsto (fun n => inner ℂ (u n) (u n)) atTop (𝓝 c) :=
    h.comp (show Tendsto (fun n : ℕ => (n,n)) atTop atTop by
      rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id)
  have ha : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hb : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have dr := Complex.continuous_re.continuousAt.tendsto.comp diag
  have cr := Complex.continuous_re.continuousAt.tendsto.comp h
  have e := (((dr.comp ha).sub (cr.const_mul 2)).add (dr.comp hb))
  rw [show c.re - 2*c.re+c.re = 0 by ring] at e
  have lim : Tendsto (fun n : ℕ × ℕ => ‖u n.1-u n.2‖^2) atTop (𝓝 0) := by
    refine e.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa [dist_eq_norm] using lim.sqrt

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {A : WightmanTheory H T.labels}

structure Letter (T : Hierarchy C) where
  l : T.labels.carrier
  y : Spacetime
  h : ℝ

def turn (A : WightmanTheory H T.labels) (a : Letter T) : Letter T :=
  ⟨A.adjointLabel a.l,a.y,-a.h⟩

def smearLetter (r : Width) (a : Letter T) :=
  (a.l,site r a.y a.h Complex.I)

def regular (A : WightmanTheory H T.labels) (w : List (Letter T)) (r : Width) :=
  (A.fields.vector (w.map (smearLetter r))).1

def gramList (A : WightmanTheory H T.labels) (v w : List (Letter T)) :=
  v.reverse.map (turn A) ++ w

def ordered (w : List (Letter T)) := w.Pairwise fun a b => a.h < b.h
def above (w : List (Letter T)) := ordered w ∧ ∀ a ∈ w, 0 < a.h

def value (S : PhaseSource T x H A) (w : List (Letter T)) :=
  lineWave S (fun i => (w.get i).l) (fun i => (w.get i).h)
    Complex.I (WithLp.toLp 2 (fun i => (w.get i).y))

theorem turnSite (r : Width) (y : Spacetime) (h : ℝ) :
    conjugateTest (site r y h Complex.I) = site r y (-h) Complex.I := by
  ext1 p
  change starRingEnd ℂ ((((r.val:ℂ)^4)⁻¹) * Complex.exp
    (gaussianPhase (rate r) y (pureTime h) Complex.I p)) =
    (((r.val:ℂ)^4)⁻¹) * Complex.exp (gaussianPhase (rate r) y (pureTime (-h)) Complex.I p)
  have e : pureTime (-h) = -pureTime h := by ext i; by_cases hi : i = timeAxis <;> simp [pureTime,hi]
  simp [e,gaussianPhase,← Complex.exp_conj,inner_neg_left,show starRingEnd ℂ 2 = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

theorem gramOrder {v w : List (Letter T)} (hv : above v) (hw : above w) :
    ordered (gramList A v w) := by
  rw [ordered,gramList,List.pairwise_append,List.pairwise_map,List.pairwise_reverse]
  refine ⟨hv.1.imp (by intro a b hab; exact neg_lt_neg hab),hw.1,?_⟩
  intro a ha b hb
  obtain ⟨a,ha2,rfl⟩ := List.mem_map.mp ha
  exact lt_trans (neg_neg_of_pos (hv.2 a (List.mem_reverse.mp ha2))) (hw.2 b hb)

theorem adjointMove (S : PhaseSource T x H A) (v : List (Letter T)) (r : Width)
    (w : List (T.labels.carrier × TestFunction)) :
    inner ℂ (regular A v r) (A.fields.vector w).1 =
    inner ℂ A.fields.vacuum.1
      (A.fields.vector ((v.reverse.map (turn A)).map (smearLetter r) ++ w)).1 := by
  induction v generalizing w with
  | nil => simp [regular,FieldSystem.vector]
  | cons a v ih =>
    simp only [regular,List.map_cons,smearLetter,FieldSystem.vector] at *
    rw [S.axioms.w1.adjoint,turnSite]
    simpa [turn,smearLetter,FieldSystem.vector,List.append_assoc] using
      ih ((A.adjointLabel a.l,site r a.y (-a.h) Complex.I)::w)
end SpectralTransfer

end

-- PointVector.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def scaleN (n : ℕ) : Width := ⟨1 / (n+1:ℝ),by positivity⟩

theorem scaleLimit : Tendsto (fun n => (scaleN n).val) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem splitList {α β : Type} (u v : List α) (f g : α → β) :
    List.ofFn (fun i : Fin (u++v).length =>
      (if i.val < u.length then f else g) ((u++v).get i)) = u.map f ++ v.map g := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_ofFn,List.get_eq_getElem]
  by_cases e : i < u.length
  · simp [e,List.getElem_append_left]
  · simp [e,List.getElem_append_right,le_of_not_gt e]

theorem gramLimit (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) :
    Tendsto (fun n : ℕ × ℕ =>
      inner ℂ (regular A v (scaleN n.1)) (regular A w (scaleN n.2)))
        atTop (𝓝 (value S (gramList A v w))) := by
  let u := v.reverse.map (turn A)
  let L := u ++ w
  let r := fun n : ℕ × ℕ => fun i : Fin L.length =>
    if i.val < u.length then scaleN n.1 else scaleN n.2
  have hr : ∀ i, Tendsto (fun n => (r n i).val) atTop (𝓝 0) := by
    intro i
    dsimp only [r]
    rw [← prod_atTop_atTop_eq]
    by_cases e : i.val < u.length
    · simp only [if_pos e]; exact scaleLimit.comp tendsto_fst
    · simp only [if_neg e]; exact scaleLimit.comp tendsto_snd
  have hh : StrictMono (fun i => (L.get i).h) :=
    fun _ _ h => List.pairwise_iff_get.mp (gramOrder (A := A) hv hw) _ _ h
  apply (narrow S (fun i => (L.get i).l) r hr
    (WithLp.toLp 2 fun i => (L.get i).y) hh).congr'
  filter_upwards with n
  unfold FieldSystem.vacuumExpectation
  rw [show inner ℂ (regular A v _) (regular A w _) = _ from
    adjointMove S v (scaleN n.1) (w.map (smearLetter (scaleN n.2)))]
  apply congrArg (fun z => inner ℂ A.fields.vacuum.1 (A.fields.vector z).1)
  rw [← splitList]
  apply congrArg List.ofFn
  funext i
  change smearLetter (r n i) (L.get i) = _
  dsimp only [r]
  split <;> rfl

def sharp (A : WightmanTheory H T.labels) (v : List (Letter T)) :=
  limUnder atTop (fun n => regular A v (scaleN n))

theorem sharpLimit (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v) :
    Tendsto (fun n => regular A v (scaleN n)) atTop (𝓝 (sharp A v)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (gramCauchy (H := H) (gramLimit S hv hv)))

theorem sharpGram (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) :
    inner ℂ (sharp A v) (sharp A w) = value S (gramList A v w) := by
  have h := gramLimit S hv hw
  rw [← prod_atTop_atTop_eq] at h
  exact tendsto_nhds_unique (((sharpLimit S hv).comp tendsto_fst).inner (𝕜 := ℂ)
    ((sharpLimit S hw).comp tendsto_snd)) h

#print axioms sharpGram
end SpectralTransfer

end

-- Weak.lean
noncomputable section



open YangMills Filter Topology
open scoped InnerProductSpace Uniformity
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {H : HilbertSpace}

/-- Convergence of the diagonal and one column implies strong convergence. -/
theorem gramTendsto {α : Type} {f : Filter α} {u : α → H.carrier} {v : H.carrier}
    (diag : Tendsto (fun a => inner ℂ (u a) (u a)) f (𝓝 (inner ℂ v v)))
    (col : Tendsto (fun a => inner ℂ v (u a)) f (𝓝 (inner ℂ v v))) :
    Tendsto u f (𝓝 v) := by
  have dr := Complex.continuous_re.continuousAt.tendsto.comp diag
  have cr := Complex.continuous_re.continuousAt.tendsto.comp col
  have e := ((tendsto_const_nhds (f := f) (x := (inner ℂ v v).re)).sub
    (cr.const_mul 2)).add dr
  rw [show (inner ℂ v v).re - 2*(inner ℂ v v).re + (inner ℂ v v).re = 0 by ring] at e
  have lim : Tendsto (fun a => ‖v-u a‖^2) f (𝓝 0) := by
    refine e.congr' (Eventually.of_forall fun a => ?_)
    dsimp only [Function.comp_apply]
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev v] using lim.sqrt

/-- Weak holomorphy on the ambient space from the Gram kernel alone. -/
theorem weakAnalytic {U : Set ℂ} (ho : IsOpen U) (V : ℂ → H.carrier)
    (diag : ContinuousOn (fun z => inner ℂ (V z) (V z)) U)
    (cols : ∀ a ∈ U, DifferentiableOn ℂ (fun z => inner ℂ (V a) (V z)) U)
    (w : H.carrier) : AnalyticOnNhd ℂ (fun z => inner ℂ w (V z)) U := by
  have hv : ∀ z ∈ U, ContinuousAt V z := by
    intro z hz
    exact gramTendsto (H := H) (diag.continuousAt (ho.mem_nhds hz))
      ((cols z hz).continuousOn.continuousAt (ho.mem_nhds hz))
  let M := Submodule.span ℂ (V '' U)
  obtain ⟨p,hp,hw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := M.topologicalClosure) w
  have col (u : H.carrier) (hu : u ∈ M) :
      DifferentiableOn ℂ (fun z => inner ℂ u (V z)) U := by
    induction hu using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      exact cols b hb
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [inner_add_left]
      exact ha.add hb
    | smul c a _ ha =>
      simp only [inner_smul_left]
      exact ha.const_mul _
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (M : Set H.carrier) from hp)
  have hloc : TendstoLocallyUniformlyOn (fun i z => inner ℂ (u i) (V z))
      (fun z => inner ℂ p (V z)) atTop U := by
    rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hl : Tendsto (fun q : ℕ × ℂ => V q.2) (atTop ×ˢ 𝓝 z) (𝓝 (V z)) :=
      (hv z hz).tendsto.comp tendsto_snd
    exact (((tendsto_const_nhds (x := p)).inner (𝕜 := ℂ) hl).prodMk_nhds
      ((lim.comp tendsto_fst).inner (𝕜 := ℂ) hl)).mono_right (nhds_le_uniformity _)
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (hloc.differentiableOn (Eventually.of_forall fun i => col _ (hu i)) ho).congr
  intro z hz
  have hmem : V z ∈ M.topologicalClosure :=
    M.le_topologicalClosure (Submodule.subset_span (Set.mem_image_of_mem _ hz))
  have h := Submodule.inner_left_of_mem_orthogonal hmem hw
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h
#print axioms weakAnalytic
end SpectralTransfer

end

-- Translate.lean
noncomputable section


open YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def move (b : Spacetime) (a : Letter T) : Letter T := {a with y := a.y + b}

theorem moveAbove {v : List (Letter T)} (hv : above v) (b : Spacetime) :
    above (v.map (move b)) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hv.1
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact hv.2 c hc

theorem pullSite (A : WightmanTheory H T.labels) (r : Width) (a : Letter T) (b : Spacetime) :
    A.poincare.onTests (A.poincare.pureTranslation b) (site r a.y a.h Complex.I) =
      site r (a.y + b) a.h Complex.I := by
  ext1 p
  rw [A.poincare.pullback,(A.poincare.translationCoordinates b).1,
    (A.poincare.translationCoordinates b).2,inv_one]
  change _ * Complex.exp (gaussianPhase _ a.y _ _ (p-b)) =
    _ * Complex.exp (gaussianPhase _ (a.y+b) _ _ p)
  rw [gaussianPhase,gaussianPhase,sub_sub,add_comm b]

theorem covariance (S : PhaseSource T x H A) (w : List (Letter T)) (b : Spacetime) (r : Width) :
    A.translations.operator b (regular A w r) = regular A (w.map (move b)) r := by
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact S.axioms.w2.vacuumInvariant _
  | cons a w ih =>
    simp only [regular,List.map_cons,smearLetter,FieldSystem.vector] at *
    rw [S.axioms.w2.fieldCovariance,S.translations,pullSite]
    have he : (⟨_,S.axioms.w2.domainInvariant (A.poincare.pureTranslation b)
      (A.fields.vector (w.map (smearLetter r))).2⟩ : A.fields.domain) =
      A.fields.vector ((w.map (move b)).map (smearLetter r)) := Subtype.ext ih
    rw [he]
    rfl

theorem sharpMove (S : PhaseSource T x H A) {w : List (Letter T)}
    (hw : above w) (b : Spacetime) :
    sharp A (w.map (move b)) = A.translations.operator b (sharp A w) := by
  apply tendsto_nhds_unique (sharpLimit S (moveAbove hw b))
  exact (((A.translations.operator b).continuous.continuousAt.tendsto).comp
    (sharpLimit S hw)).congr' (Eventually.of_forall fun n => covariance S w b _)
#print axioms sharpMove
end SpectralTransfer

end

-- Curve.lean
noncomputable section



open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def stamp (a : Letter T) := (time a.y:ℂ) + Complex.I * a.h
def sample {α : Type} (S : PhaseSource T x H A) (v : List α) (f : α → Letter T) :=
  S.wave v.length (fun i => stamp (f (v.get i)))
    (fun i => spatial (f (v.get i)).y) (fun i => (f (v.get i)).l)

theorem sampleValue {α : Type} (S : PhaseSource T x H A) (v : List α)
    (f : α → Letter T) : sample S v f = value S (v.map f) := by
  let eval := fun (n : ℕ) (g : Fin n → Letter T) => S.wave n
    (fun i => stamp (g i)) (fun i => spatial (g i).y) (fun i => (g i).l)
  have e {m n : ℕ} (g : Fin m → Letter T) (k : Fin n → Letter T)
      (h : m = n) (he : ∀ i, g i = k (i.cast h)) : eval m g = eval n k := by
    subst n
    rw [show g = k from funext he]
  exact e (fun i => f (v.get i)) (v.map f).get (by simp)
    (by intro i; simp [List.get_eq_getElem])

theorem sampleInside {α : Type} {v : List α} {f : α → Letter T}
    (h : ordered (v.map f)) :
    (fun i => stamp (f (v.get i))) ∈ Hierarchy.orderedTube v.length := by
  rw [ordered,List.pairwise_map] at h
  intro i j hij
  simpa [stamp] using List.pairwise_iff_get.mp h i j hij

def along (s : Letter T → ℝ) (z : ℂ) (a : Letter T) : Letter T :=
  ⟨a.l,a.y + pureTime (z.im*s a),a.h-z.re*s a⟩

theorem timeAlong (s : Letter T → ℝ) (z : ℂ) (a : Letter T) :
    stamp (along s z a) = stamp a - Complex.I * z * s a := by
  simp [stamp,along,time,pureTime]
  linear_combination (-(Complex.I:ℂ) * (s a:ℂ)) * (Complex.re_add_im z) +
    ((z.im:ℂ) * (s a:ℂ)) * Complex.I_sq

theorem spaceAlong (s : Letter T → ℝ) (z : ℂ) (a : Letter T) :
    spatial (along s z a).y = spatial a.y := by
  ext j
  simp [spatial,along,pureTime]

def chart (v w : List (Letter T)) : List (Letter T ⊕ Letter T) :=
  v.reverse.map Sum.inl ++ w.map Sum.inr

def both (A : WightmanTheory H T.labels) (s : Letter T → ℝ) (b z : ℂ) :
    Letter T ⊕ Letter T → Letter T := Sum.elim (turn A ∘ along s b) (along s z)

theorem chartEq (A : WightmanTheory H T.labels) (s : Letter T → ℝ) (b z : ℂ)
    (v w : List (Letter T)) :
    (chart v w).map (both A s b z) =
      gramList A (v.map (along s b)) (w.map (along s z)) := by
  simp only [gramList,chart,List.map_append,List.map_map,← List.map_reverse]
  rfl

theorem bothSpace (s : Letter T → ℝ) (b z : ℂ) (i : Letter T ⊕ Letter T) :
    spatial (both A s b z i).y = spatial (both A s 0 0 i).y := by
  cases i <;> simp [both,turn,spaceAlong]

theorem bothTime (s : Letter T → ℝ) (i : Letter T ⊕ Letter T) :
    Continuous fun z : ℂ => stamp (both A s z z i) := by
  cases i with
  | inl a =>
    have e (b : ℂ) : stamp (turn A (along s b a)) = starRingEnd ℂ (stamp (along s b a)) := by
      simp [stamp,turn]
    change Continuous (fun z : ℂ => stamp (turn A (along s z a)))
    simp only [e,timeAlong]
    fun_prop
  | inr a =>
    change Continuous (fun z : ℂ => stamp (along s z a))
    simp only [timeAlong]
    fun_prop

theorem bothHol (s : Letter T → ℝ) (b : ℂ) (i : Letter T ⊕ Letter T) :
    Differentiable ℂ fun z => stamp (both A s b z i) := by
  cases i
  · simp only [both,Sum.elim_inl]; fun_prop
  · simp only [both,Sum.elim_inr,timeAlong]; fun_prop

theorem curveAnalytic (S : PhaseSource T x H A) (v : List (Letter T)) (s : Letter T → ℝ)
    {U : Set ℂ} (ho : IsOpen U) (hu : ∀ z ∈ U, above (v.map (along s z)))
    (w : H.carrier) :
    AnalyticOnNhd ℂ (fun z => inner ℂ w (sharp A (v.map (along s z)))) U := by
  let L := chart v v
  let f := both A s
  let space := fun i => spatial (f 0 0 (L.get i)).y
  let labels := fun i => (f 0 0 (L.get i)).l
  let t := fun b z i => stamp (f b z (L.get i))
  have ok (b z) (hb : b ∈ U) (hz : z ∈ U) : t b z ∈ Hierarchy.orderedTube L.length := by
    apply sampleInside
    rw [show L.map (f b z) = _ from chartEq A s b z v v]
    exact gramOrder (hu b hb) (hu z hz)
  have eq (b z) (hb : b ∈ U) (hz : z ∈ U) :
      inner ℂ (sharp A (v.map (along s b))) (sharp A (v.map (along s z))) =
        S.wave L.length (t b z) space labels := by
    rw [sharpGram S (hu b hb) (hu z hz),← chartEq,← sampleValue]
    have hs : (fun i => spatial (f b z (L.get i)).y) = space :=
      funext fun i => bothSpace s b z _
    have hl : (fun i => (f b z (L.get i)).l) = labels := by
      funext i
      have e (j) : (both A s b z j).l = (both A s 0 0 j).l := by cases j <;> rfl
      exact e _
    unfold sample
    rw [hs,hl]
  apply weakAnalytic (H := H) ho (fun z => sharp A (v.map (along s z)))
  · have hc : Continuous (fun z => t z z) := by
      apply continuous_pi
      intro i
      exact bothTime (A := A) s (L.get i)
    exact ((S.continuous L.length labels).comp
      (f := fun z => (t z z,space)) ((hc.prodMk continuous_const).continuousOn)
      (fun z hz => ⟨ok z z hz hz,Set.mem_univ _⟩)).congr fun z hz => eq z z hz hz
  · intro b hb
    have hd : Differentiable ℂ (t b) :=
      differentiable_pi.mpr fun i => bothHol (A := A) s b (L.get i)
    exact ((S.holomorphic L.length labels space).comp hd.differentiableOn
      (fun z hz => ok b z hb hz)).congr fun z hz => eq b z hb hz
#print axioms curveAnalytic
end SpectralTransfer

end

-- Walk.lean
noncomputable section


open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def upBy (r : ℝ) (a : Letter T) : Letter T := {a with h := a.h + r}

theorem upAbove {v : List (Letter T)} (hv : above v) {r : ℝ} (hr : 0 ≤ r) :
    above (v.map (upBy r)) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hv.1.imp fun h => by simpa [upBy] using h
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact add_pos_of_pos_of_nonneg (hv.2 c hc) hr

def zone (v : List (Letter T)) := {z : ℂ | ∀ a ∈ v, z.re < a.h}
theorem zoneOpen (v : List (Letter T)) : IsOpen (zone v) := by
  induction v with
  | nil => simp [zone]
  | cons a v ih =>
    have e : zone (a::v) = {z : ℂ | z.re < a.h} ∩ zone v := by
      ext z; simp [zone]
    rw [e]
    exact (isOpen_lt Complex.continuous_re continuous_const).inter ih

theorem zoneConnected (v : List (Letter T)) : IsPreconnected (zone v) := by
  have h : Convex ℝ (zone v) := by
    intro z hz w hw a b ha hb e c hc
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    have u := hz c hc
    have t := hw c hc
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_add] at e
      simpa [← ha,e] using t
    nlinarith [mul_lt_mul_of_pos_left u ha,mul_le_mul_of_nonneg_left t.le hb,
      congrArg (fun r => r*c.h) e]
  exact h.isPreconnected

def walk (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v) :
    Orbit A (sharp A v) where
  U := zone v
  connected := zoneConnected v
  contains t ht a ha := by simpa using lt_of_le_of_lt (neg_nonpos.mpr ht) (hv.2 a ha)
  V z := sharp A (v.map (along (fun _ => 1) z))
  analytic w := by
    apply curveAnalytic S v _ (zoneOpen _) _ w
    intro z hz
    constructor
    · rw [ordered,List.pairwise_map]
      exact hv.1.imp fun h => by simpa [along] using h
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    simpa [along] using hz c hc
  realTime a := by
    rw [← sharpMove S hv]
    have e : along (T := T) (fun _ => 1) (a*Complex.I) = move (pureTime a) := by
      funext u
      simp [along,move]
    rw [e]

theorem walkValue (S : PhaseSource T x H A) {v : List (Letter T)}
    (hv : above v) (t : ℝ) :
    (walk S hv).V (-t:ℝ) = sharp A (v.map (upBy t)) := by
  have e : along (T := T) (fun _ => 1) (-t:ℝ) = upBy t := by
    funext u
    simp [along,upBy,pureTime]
  change sharp A (v.map _) = _
  rw [e]

theorem gramShift (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) (t : ℝ) :
    value S ((gramList A v w).map (upBy t)) = value S (gramList A v w) := by
  let L := gramList A v w
  let a := fun i => stamp (L.get i)
  let p := fun i => spatial (L.get i).y
  let l := fun i => (L.get i).l
  let F := fun z : ℂ => S.wave L.length (fun i => a i - Complex.I*z) p l
  have h : StrictMono (fun i => (L.get i).h) :=
    fun _ _ hij => List.pairwise_iff_get.mp (gramOrder (A := A) hv hw) _ _ hij
  have hol : AnalyticOnNhd ℂ F Set.univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    apply (S.holomorphic L.length l p).comp (f := fun z i => a i - Complex.I*z)
    · fun_prop
    intro z _ i j hij
    simpa [a,stamp] using h hij
  have eq : ∀ b : ℝ, F (b*Complex.I) = value S L := by
    intro b
    have gm : L.map (move (pureTime b)) =
        gramList A (v.map (move (pureTime b))) (w.map (move (pureTime b))) := by
      simp only [L,gramList,List.map_append,List.map_map,← List.map_reverse]
      rfl
    have g : F (b*Complex.I) = value S (L.map (move (pureTime b))) := by
      rw [← sampleValue]
      have tt : (fun i => a i - Complex.I*(b*Complex.I)) =
          fun i => stamp (move (pureTime b) (L.get i)) := by
        funext i
        simp [a,stamp,move,time,pureTime,← mul_assoc,mul_right_comm Complex.I (b:ℂ)]
        ring_nf
      have sp : (fun i => spatial (move (pureTime b) (L.get i)).y) = p := by
        funext i
        ext j
        simp [move,p,spatial,pureTime]
      unfold sample F
      rw [tt,sp]
      rfl
    rw [g,gm,← sharpGram S (moveAbove hv _) (moveAbove hw _),sharpMove S hv,sharpMove S hw]
    let B : H.carrier →ₗᵢ[ℂ] H.carrier :=
      ⟨(A.translations.operator (pureTime b)).toLinearMap,A.translations.unitary _⟩
    exact (B.inner_map_map _ _).trans (sharpGram S hv hw)
  have e := imaginaryAxis F (fun _ => value S L) isPreconnected_univ
    (Set.mem_univ _) hol analyticOnNhd_const eq (Set.mem_univ ((-t:ℝ):ℂ))
  have tt : (fun i => a i - Complex.I*(-t:ℝ)) = fun i => stamp (upBy t (L.get i)) := by
    funext i
    simp [a,stamp,upBy]; ring
  rw [← sampleValue]
  unfold F at e
  rw [tt] at e
  exact e

theorem walkPair (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    inner ℂ (sharp A (v.map (upBy s))) (sharp A (v.map (upBy t))) =
    inner ℂ (sharp A v) ((walk S hv).V (-(s+t):ℝ)) := by
  rw [walkValue,sharpGram S (upAbove hv hs) (upAbove hv ht),
    sharpGram S hv (upAbove hv (add_nonneg hs ht)),
    ← gramShift S (upAbove hv hs) (upAbove hv ht) s]
  have e : upBy s ∘ turn A ∘ upBy s = turn A := by
    funext a; simp [upBy,turn]
  have e' : upBy (T := T) s ∘ upBy t = upBy (s+t) := by
    funext a; simp [upBy,add_assoc,add_comm t]
  simp only [gramList,List.map_append,List.map_map,← List.map_reverse,e,e']
#print axioms walkPair
end SpectralTransfer

end

-- Wick.lean
noncomputable section


open YangMills YangMills.Reconstruction YangMills.Wilson YangMills.Wilson.ObservablePhases
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def eraseTime (p : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun i => if i = timeAxis then 0 else p i)

def encode (T : Hierarchy C) (p : Spacetime × C.Token) : Letter T :=
  ⟨WilsonData.physicalLabel T p.2,eraseTime p.1,time p.1⟩

def pointsOf (T : Hierarchy C) (v : PositiveWord C) := v.w.val.map (encode T)
def chronological (v : PositiveWord C) :=
  v.w.val.Pairwise (fun a b => time a.1 < time b.1)

theorem pointsAbove {v : PositiveWord C} (h : chronological v) :
    above (pointsOf T v) := by
  constructor
  · rw [ordered,pointsOf,List.pairwise_map]
    exact h
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact v.positive b.1 (List.mem_map_of_mem hb)

theorem readValue (S : PhaseSource T x H A) (v : Word C)
    (hv : ordered (v.map (encode T))) :
    ObservablePhases.read T (some x) v = value S (v.map (encode T)) := by
  rw [← sampleValue]
  rw [ordered,List.pairwise_map] at hv
  let p : Points v.length := WithLp.toLp 2 (fun i => (v.get i).1)
  have h : StrictMono (fun i => time (p i)) :=
    fun i j hij => List.pairwise_iff_get.mp hv i j hij
  have e := S.euclidean v.length (fun i => T.project (v.get i).2) p h
  have t : Hierarchy.imaginaryTimes p = fun i => stamp (encode T (v.get i)) := by
    funext i
    simp [Hierarchy.imaginaryTimes,p,stamp,encode,time,eraseTime,mul_comm]
  have s : Hierarchy.spatialPoints p = fun i => spatial (encode T (v.get i)).y := by
    funext i
    ext j
    simp [Hierarchy.spatialPoints,p,encode,spatial,eraseTime]
  rw [t,s] at e
  exact e.symm

theorem crossEncode (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (v w : PositiveWord C) (s t : ℝ) :
    (crossWord D v w s t).map (encode T) =
      gramList A ((pointsOf T v).map (upBy s)) ((pointsOf T w).map (upBy t)) := by
  have mv (a : ℝ) (p : Spacetime × C.Token) :
      encode T (advance a p.1,p.2) = upBy a (encode T p) := by
    have he : eraseTime (advance a p.1) = eraseTime p.1 := by
      ext i; by_cases hi : i = timeAxis <;> simp [eraseTime,advance,hi]
    simp only [encode,upBy,he]
    simp [time,advance]
  have fv (p : Spacetime × C.Token) :
      encode T (flipTime p.1,D.starToken p.2) = turn A (encode T p) := by
    have he : eraseTime (flipTime p.1) = eraseTime p.1 := by
      ext i; by_cases hi : i = timeAxis <;> simp [eraseTime,flipTime,hi]
    simp only [encode,turn,he,ad.respects,S.commonAdjoint]
    simp [time,flipTime]
  let f := fun p : Spacetime × C.Token => (flipTime p.1,D.starToken p.2)
  change ((later s v).reverse.map f ++ later t w).map (encode T) = _
  rw [List.map_append,List.map_map,show encode T ∘ f = turn A ∘ encode T from funext fv,
    ← List.map_map,List.map_reverse]
  have hm (v : PositiveWord C) (a : ℝ) : (later a v).map (encode T) = (pointsOf T v).map (upBy a) := by
    unfold later pointsOf
    rw [List.map_map,List.map_map]
    exact congrArg (fun g => v.w.val.map g) (funext (mv a))
  rw [hm,hm]
  rfl

theorem pairEncode (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (v : PositiveWord C) (s t : ℝ) :
    (pairWord D v s t).map (encode T) =
      gramList A ((pointsOf T v).map (upBy s)) ((pointsOf T v).map (upBy t)) := by
  exact crossEncode S ad v v s t

theorem wickIdentity (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v : PositiveWord C} (hv : chronological v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ObservablePhases.read T (some x) (pairWord D v s t) =
    inner ℂ (sharp A (pointsOf T v)) ((walk S (pointsAbove hv)).V (-(s+t):ℝ)) := by
  have ha := pointsAbove (T := T) hv
  have ho : ordered ((pairWord D v s t).map (encode T)) := by
    rw [pairEncode S ad]; exact gramOrder (upAbove ha hs) (upAbove ha ht)
  rw [readValue S _ ho,pairEncode S ad,← sharpGram S (upAbove ha hs) (upAbove ha ht)]
  exact walkPair S ha hs ht
#print axioms wickIdentity
end SpectralTransfer

end

-- Levy.lean
noncomputable section




open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800

open scoped Classical in
def unitLaw (μ : Measure Spacetime) [IsFiniteMeasure μ] : ProbabilityMeasure Spacetime :=
  if h : μ Set.univ ≠ 0 then
    ⟨(μ Set.univ)⁻¹ • μ,⟨by
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem massNonzero (μ : Measure Spacetime) [IsFiniteMeasure μ] :
    charFun μ 0 ≠ 0 ↔ μ Set.univ ≠ 0 := by
  rw [charFun_zero,Ne,Complex.ofReal_eq_zero,measureReal_eq_zero_iff]

theorem unitLawChar (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (h : charFun μ 0 ≠ 0) (t : Spacetime) :
    charFun (unitLaw μ) t = charFun μ t / charFun μ 0 := by
  rw [unitLaw,dif_pos ((massNonzero μ).mp h)]
  change charFun ((μ Set.univ)⁻¹ • μ) t = _
  rw [charFun_zero,charFun_apply,charFun_apply]
  simp only [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    Complex.ofReal_inv,measureReal_def,div_eq_mul_inv,mul_comm]

theorem unitLawNull (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (h : charFun μ 0 ≠ 0) {B : Set Spacetime} :
    (unitLaw μ : Measure Spacetime) B = 0 ↔ μ B = 0 := by
  rw [unitLaw,dif_pos ((massNonzero μ).mp h)]
  change ((μ Set.univ)⁻¹ • μ) B = 0 ↔ _
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero]
  simp [measure_ne_top]

/-- For the band argument, convergence of translated scalar pairings is sufficient.
    No convergence of the vectors in the Hilbert space is required. -/
theorem openNull {μ : Measure Spacetime} [IsFiniteMeasure μ]
    {ν : ℕ → Measure Spacetime} [∀ n, IsFiniteMeasure (ν n)] {B : Set Spacetime}
    (ho : IsOpen B) (hn : ∀ n, ν n B = 0)
    (hc : ∀ t, Tendsto (fun n => charFun (ν n) t) atTop (𝓝 (charFun μ t))) :
    μ B = 0 := by
  by_cases hz : charFun μ 0 = 0
  · have h : μ Set.univ = 0 := by simpa [charFun_zero,measureReal_eq_zero_iff] using hz
    exact measure_mono_null (Set.subset_univ B) h
  have he : ∀ᶠ n in atTop, charFun (ν n) 0 ≠ 0 := (hc 0).eventually_ne hz
  have hl : Tendsto (fun n => unitLaw (ν n)) atTop (𝓝 (unitLaw μ)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    rw [unitLawChar μ hz]
    apply ((hc t).div (hc 0) hz).congr'
    filter_upwards [he] with n h using (unitLawChar (ν n) h t).symm
  have zero : (fun n => (unitLaw (ν n) : Measure Spacetime) B) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [he] with n h using (unitLawNull (ν n) h).mpr (hn n)
  have bound := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl ho
  rw [liminf_congr zero,liminf_const] at bound
  exact (unitLawNull μ hz).mp (le_bot_iff.mp bound)

variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ} {δ : ℝ}

theorem passBand (h0 : Q.W0) (u : ℕ → H.carrier) (v : H.carrier)
    (hu : ∀ n, Q.energyMomentum.projection (band δ) (u n) = 0)
    (hv : ∀ b, Tendsto (fun n => inner ℂ (u n) (Q.translations.operator b (u n)))
      atTop (𝓝 (inner ℂ v (Q.translations.operator b v)))) :
    Q.energyMomentum.projection (band δ) v = 0 := by
  have ho : IsOpen (band δ) :=
    (isOpen_lt continuous_const timeCont).inter (isOpen_lt timeCont continuous_const)
  apply (nullProjection _ (measurableBand δ) _).mp
  apply openNull (ν := fun n => Q.energyMomentum.diagonal (u n)) ho
    (fun n => (nullProjection _ (measurableBand δ) _).mpr (hu n))
  intro b
  simp only [h0.spectralRepresentation]
  exact hv b
#print axioms passBand
end SpectralTransfer

end

-- Paired.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {n : ℕ}

def twin {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β) :
    Fin (n+n) → β := Fin.append (fun i => f (v i.rev)) w

@[simp] theorem twinLeft {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (i.castAdd n) = f (v i.rev) := Fin.append_left _ _ _
@[simp] theorem twinRight {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (Fin.natAdd n i) = w i := Fin.append_right _ _ _

theorem twinList {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β) :
    List.ofFn (twin f v w) = (List.ofFn v).reverse.map f ++ List.ofFn w := by
  rw [twin,List.ofFn_fin_append]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [List.getElem_reverse]
  congr 2
  apply Fin.ext
  simp [Fin.val_rev]; omega

@[simp] theorem twinAdd {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (i.addNat n) = w i := by
  rw [show i.addNat n = Fin.natAdd n i by ext; simp [Nat.add_comm],twinRight]

def pack (p q : Points n) : Points (n+n) := WithLp.toLp 2 (twin id p.ofLp q.ofLp)

@[simp] theorem packLeft (p q : Points n) (i : Fin n) :
    pack p q (i.castAdd n) = p i.rev := twinLeft id p.ofLp q.ofLp i
@[simp] theorem packRight (p q : Points n) (i : Fin n) :
    pack p q (Fin.natAdd n i) = q i := twinRight id p.ofLp q.ofLp i

@[simp] theorem packAdd (p q : Points n) (i : Fin n) :
    pack p q (i.addNat n) = q i := by
  rw [show i.addNat n = Fin.natAdd n i by ext; simp [Nat.add_comm],packRight]

def packed (n : ℕ) : WithLp 2 (Points n × Points n) ≃ₗᵢ[ℝ] Points (n+n) where
  toFun u := pack u.fst u.snd
  invFun p := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n => p (i.rev.castAdd n)),
    WithLp.toLp 2 (fun i : Fin n => p (Fin.natAdd n i)))
  left_inv u := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> ext i <;> simp
  right_inv p := by
    ext i
    cases i using Fin.addCases <;> simp
  map_add' a b := by
    ext i
    cases i using Fin.addCases <;> simp
  map_smul' c a := by
    ext i
    cases i using Fin.addCases <;> simp
  norm_map' u := by
    have s {m : ℕ} (p : Points m) : ‖p‖^2 = ∑ i, ‖p i‖^2 := by
      simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pack u.fst u.snd‖^2 = ‖u‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,s (pack _ _),s u.fst,s u.snd,Fin.sum_univ_add]
    simp only [packLeft,packRight]
    apply congrArg (· + ∑ i, ‖u.snd i‖^2)
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

theorem packPreserving (n : ℕ) :
    MeasurePreserving (fun u : Points n × Points n => pack u.1 u.2) volume volume :=
  (packed n).measurePreserving.comp (WithLp.volume_preserving_toLp (Points n) (Points n))

theorem packIntegral (f : Points (n+n) → ℂ) (hf : Integrable f) :
    (∫ p, f p) = ∫ p : Points n, ∫ q : Points n, f (pack p q) := by
  have he := packPreserving n
  rw [← he.map_eq] at hf ⊢
  rw [integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    he.measurable.aemeasurable).mp hf)

theorem tensorPair (f g : Fin n → TestFunction) (p q : Points n) :
    Hierarchy.tensorTest (twin conjugateTest f g) (pack p q) =
      starRingEnd ℂ (Hierarchy.tensorTest f p) * Hierarchy.tensorTest g q := by
  unfold Hierarchy.tensorTest
  rw [Fin.prod_univ_add,map_prod]
  simp only [packLeft,packRight,twinLeft,twinRight]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
#print axioms packIntegral
end SpectralTransfer

end

-- Slices.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {r : ℝ} {h : Fin n → ℝ}

def height (n : ℕ) (i : Fin n) : ℝ := i.val + 1

structure Good (h : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < h i
  mono : StrictMono h

theorem heightGood (n : ℕ) : Good (height n) where
  pos i := by unfold height; positivity
  mono _ _ hij := by unfold height; exact_mod_cast Nat.add_lt_add_right hij 1

def row (l : Fin n → T.labels.carrier) (h : Fin n → ℝ) (r : ℝ) (p : Points n) :
    Fin n → Letter T := fun i => ⟨l i,p i,r*h i⟩

theorem rowAbove (l : Fin n → T.labels.carrier) (hh : Good h) (hr : 0 < r)
    (p : Points n) : above (List.ofFn (row (T := T) l h r p)) := by
  constructor
  · rw [ordered,List.pairwise_ofFn]
    exact fun _ _ hij => mul_lt_mul_of_pos_left (hh.mono hij) hr
  rw [List.forall_mem_ofFn_iff]
  exact fun i => mul_pos hr (hh.pos i)

theorem twinStrict (hh : Good h) : StrictMono (twin Neg.neg h h) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [twinLeft,neg_lt_neg_iff]
    apply hh.mono
    simp only [Fin.lt_def,Fin.val_rev,Fin.val_castAdd] at *
    omega
  · simp only [twinLeft,twinRight]
    exact lt_trans (neg_neg_of_pos (hh.pos _)) (hh.pos _)
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hij
    omega
  · simp only [twinRight]
    apply hh.mono
    simpa using hij

theorem valueOfFn (S : PhaseSource T x H A) (f : Fin n → Letter T) :
    value S (List.ofFn f) =
    S.wave n (fun i => stamp (f i)) (fun i => spatial (f i).y) (fun i => (f i).l) := by
  let eval := fun (m : ℕ) (g : Fin m → Letter T) => S.wave m
    (fun i => stamp (g i)) (fun i => spatial (g i).y) (fun i => (g i).l)
  have e {m k : ℕ} (g : Fin m → Letter T) (u : Fin k → Letter T)
      (h : m = k) (he : ∀ i, g i = u (i.cast h)) : eval m g = eval k u := by
    subst k
    rw [show g = u from funext he]
  exact e (List.ofFn f).get f (by simp) (by intro i; rw [List.get_ofFn])

def state (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (r : ℝ) (p : Points n) :=
  sharp A (List.ofFn (row (T := T) l h r p))

theorem stateGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) (p q : Points n) :
    inner ℂ (state A l h r p) (state A l h r q) =
    lineWave S (twin A.adjointLabel l l) (twin Neg.neg h h) (r*Complex.I) (pack p q) := by
  unfold state
  rw [sharpGram S (rowAbove l hh hr p) (rowAbove l hh hr q),gramList,← twinList,
    valueOfFn,onSlice]
  let u := twin (turn A) (row l h r p) (row l h r q)
  have et : (fun i => stamp (u i)) = Hierarchy.complexShift r (twin Neg.neg h h) (pack p q) := by
    funext i
    cases i using Fin.addCases <;> simp [u,stamp,turn,row,Hierarchy.complexShift,mul_comm]
  have es : (fun i => spatial (u i).y) = Hierarchy.spatialPoints (pack p q) := by
    funext i
    cases i using Fin.addCases <;> simp [u,row,turn,Hierarchy.spatialPoints]
  have el : (fun i => (u i).l) = twin A.adjointLabel l l := by
    funext i
    cases i using Fin.addCases <;> simp [u,row,turn]
  rw [et,es,el]

theorem packCont (n : ℕ) : Continuous (fun u : Points n × Points n => pack u.1 u.2) :=
  (packed n).continuous.comp (WithLp.prod_continuous_toLp 2 (Points n) (Points n))

theorem stateCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) : Continuous (state A l h r) := by
  have hc := (lineCont S (twin A.adjointLabel l l) (twinStrict hh)
    (show (r:ℂ)*Complex.I ∈ upper by simp [upper,hr])).comp (packCont n)
  have hc' : Continuous (fun u : Points n × Points n =>
      inner ℂ (state A l h r u.1) (state A l h r u.2)) := by
    simp only [stateGram S l hh hr]
    exact hc
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply gramTendsto (H := H)
  · exact (hc'.comp (show Continuous fun q : Points n => (q,q) from
      continuous_id.prodMk continuous_id)).continuousAt
  · exact (hc'.comp (show Continuous fun q : Points n => (p,q) from
      continuous_const.prodMk continuous_id)).continuousAt

theorem stateBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) : ∃ B : ℝ, ∀ p, ‖state A l h r p‖ ≤ B := by
  obtain ⟨B,_,hb⟩ := lineBound S (twin A.adjointLabel l l) (twinStrict hh)
    (show (r:ℂ)*Complex.I ∈ upper by simp [upper,hr])
  refine ⟨Real.sqrt B,fun p => ?_⟩
  have h := hb.self_of_nhds (pack p p)
  rw [← stateGram S l hh hr,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  simpa using Real.sqrt_le_sqrt h

def packetState (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (h : Fin n → ℝ) (r : ℝ) :=
  ∫ p, Hierarchy.tensorTest f p • state A l h r p

theorem packetIntegrable (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (hh : Good h) (hr : 0 < r) :
    Integrable fun p => Hierarchy.tensorTest f p • state A l h r p := by
  obtain ⟨g,hg,_⟩ := S.tensor n l f
  obtain ⟨B,hb⟩ := stateBound S l hh hr
  rw [← show ⇑g = Hierarchy.tensorTest f from funext hg]
  refine (g.integrable.norm.mul_const B).mono'
    (g.continuous.smul (stateCont S l hh hr)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
#print axioms packetIntegrable
end SpectralTransfer

end

-- Boundary.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {r : ℝ} {h : Fin n → ℝ}

def physical (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) :=
  (A.fields.vector (List.ofFn fun i => (l i,f i))).1

def dagger (A : WightmanTheory H T.labels) (a : T.labels.carrier × TestFunction) :=
  (A.adjointLabel a.1,conjugateTest a.2)

theorem vacuumProduct (S : PhaseSource T x H A)
    (v w : List (T.labels.carrier × TestFunction)) :
    inner ℂ (A.fields.vector v).1 (A.fields.vector w).1 =
    inner ℂ A.fields.vacuum.1 (A.fields.vector (v.reverse.map (dagger A) ++ w)).1 := by
  induction v generalizing w with
  | nil => simp [FieldSystem.vector]
  | cons a v ih =>
    rw [FieldSystem.vector,S.axioms.w1.adjoint]
    simpa [dagger,FieldSystem.vector] using ih (dagger A a :: w)

theorem vacuumTwin (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) :
    A.fields.vacuumExpectation (twin A.adjointLabel l l) (twin conjugateTest f g) =
    inner ℂ (physical A l f) (physical A l g) := by
  unfold physical FieldSystem.vacuumExpectation
  rw [vacuumProduct S,← twinList]
  apply congrArg (fun z => inner ℂ A.fields.vacuum.1 (A.fields.vector z).1)
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases <;> simp [dagger]

theorem pairIntegral {u v : Points n → H.carrier} (hu : Integrable u) (hv : Integrable v) :
    inner ℂ (∫ p, u p) (∫ q, v q) = ∫ p, ∫ q, inner ℂ (u p) (v q) := by
  rw [← inner_conj_symm,← integral_inner hu,← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  rw [inner_conj_symm,integral_inner hv]

theorem scalarLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (hh : Good h) :
    Tendsto (fun r => inner ℂ (packetState A l f h r) (packetState A l g h r))
      (𝓝[>] (0:ℝ)) (𝓝 (inner ℂ (physical A l f) (physical A l g))) := by
  let L := twin A.adjointLabel l l
  let Ht := twin Neg.neg h h
  obtain ⟨F,hF,ht⟩ := S.tensor _ L (twin conjugateTest f g)
  rw [← vacuumTwin S,← ht]
  apply (S.boundary _ L Ht (twinStrict hh) F).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  unfold packetState
  rw [packIntegral _ (S.integrable _ L Ht (twinStrict hh) r pos F),
    pairIntegral (H := H) (packetIntegrable S l f hh pos) (packetIntegrable S l g hh pos)]
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards with q
  rw [hF,tensorPair,inner_smul_left,inner_smul_right,stateGram S l hh pos,onSlice]
  unfold L Ht
  ring

def shiftedTests (A : WightmanTheory H T.labels) (b : Spacetime)
    (f : Fin n → TestFunction) := fun i => A.poincare.onTests (A.poincare.pureTranslation b) (f i)

theorem wordsMove (S : PhaseSource T x H A) (b : Spacetime)
    (w : List (T.labels.carrier × TestFunction)) :
    A.translations.operator b (A.fields.vector w).1 =
    (A.fields.vector (w.map fun a =>
      (a.1,A.poincare.onTests (A.poincare.pureTranslation b) a.2))).1 := by
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact S.axioms.w2.vacuumInvariant _
  | cons a w ih =>
    rw [FieldSystem.vector,S.axioms.w2.fieldCovariance,S.translations]
    simp only [List.map_cons,FieldSystem.vector]
    exact congrArg (fun u => (A.fields.field a.1
      (A.poincare.onTests (A.poincare.pureTranslation b) a.2) u).1) (Subtype.ext ih)

theorem physicalMove (S : PhaseSource T x H A) (b : Spacetime)
    (l : Fin n → T.labels.carrier) (f : Fin n → TestFunction) :
    A.translations.operator b (physical A l f) = physical A l (shiftedTests A b f) := by
  unfold physical
  rw [wordsMove S,List.map_ofFn]
  rfl

def everywhere (n : ℕ) (b : Spacetime) : Points n := WithLp.toLp 2 (fun _ => b)

theorem packetMove (S : PhaseSource T x H A) (b : Spacetime)
    (l : Fin n → T.labels.carrier) (f : Fin n → TestFunction) (hh : Good h) (hr : 0 < r) :
    A.translations.operator b (packetState A l f h r) =
      packetState A l (shiftedTests A b f) h r := by
  unfold packetState
  rw [← (A.translations.operator b).integral_comp_comm (packetIntegrable S l f hh hr)]
  symm
  rw [← integral_add_right_eq_self _ (everywhere n b)]
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul]
  have e : Hierarchy.tensorTest (shiftedTests A b f) (p+everywhere n b) =
      Hierarchy.tensorTest f p := by
    apply Finset.prod_congr rfl
    intro i _
    rw [shiftedTests,A.poincare.pullback,(A.poincare.translationCoordinates b).1,
      (A.poincare.translationCoordinates b).2,inv_one,PiLp.add_apply]
    change f i (p i+b-b) = _
    rw [add_sub_cancel_right]
  rw [e]
  unfold state
  rw [← sharpMove S (rowAbove l hh hr p),List.map_ofFn]
  rfl

theorem boundaryProjection (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (hh : Good h) {δ : ℝ}
    (gap : ∀ r, 0 < r → ∀ p, A.energyMomentum.projection (band δ) (state A l h r p) = 0) :
    A.energyMomentum.projection (band δ) (physical A l f) = 0 := by
  apply passBand S.axioms.w0 (fun j => packetState A l f h (scaleN j).val)
  · intro j
    unfold packetState
    rw [← (A.energyMomentum.projection _).integral_comp_comm
      (packetIntegrable S l f hh (scaleN j).property)]
    simp only [map_smul,gap _ (scaleN j).property,smul_zero,integral_zero]
  intro b
  have hlim : Tendsto (fun j => (scaleN j).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scaleLimit,Eventually.of_forall fun j => (scaleN j).property⟩
  rw [physicalMove S]
  apply ((scalarLimit S l f (shiftedTests A b f) hh).comp hlim).congr'
  exact Eventually.of_forall fun j => by dsimp only [Function.comp_apply]; rw [packetMove S b l f hh (scaleN j).property]
#print axioms boundaryProjection
end SpectralTransfer

end

-- Kernel.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {n : ℕ} {δ : ℝ}

def fromWick (P : Phases T) (ad : D.AdjointOn T)
    (v : ι → PositiveWord C) (order : ∀ i, chronological (v i)) : WickData P D v where
  V x i := sharp (P.phaseTheory x).2 (pointsOf T (v i))
  pair x i s t hs ht := by
    rw [wickIdentity (P.source x) ad (order i) hs ht]
    exact orbitLaplace (P.source x).axioms.w0 (walk (P.source x) (pointsAbove (order i)))
      (add_nonneg hs ht)

def annihilates (A : WightmanTheory H T.labels) (δ : ℝ) (v : List (Letter T)) :=
  A.energyMomentum.projection (band δ) (sharp A v) = 0

theorem bandWords (S : PhaseSource T x H A)
    (all : ∀ (n : ℕ) (l : Fin n → T.labels.carrier) (r : ℝ), 0 < r →
      ∀ p, A.energyMomentum.projection (band δ) (state A l (height n) r p) = 0) :
    SelectedPhaseDecayBound A δ := by
  let J := A.energyMomentum.projection (band δ)
  have hw (w : List (T.labels.carrier × TestFunction)) :
      J (A.fields.vector w).1 = 0 := by
    have g := boundaryProjection S (fun i => (w.get i).1) (fun i => (w.get i).2)
      (heightGood w.length) (all _ _)
    simp only [physical,Prod.mk.eta,List.ofFn_get] at g
    exact g
  have w1 := S.axioms.w1.domain
  have sub : A.fields.domain ≤ J.ker := by
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact hw w
  apply bandToDecay S.axioms.w0
  exact ContinuousLinearMap.ext fun v =>
    closure_minimal (fun _ h => sub h) J.isClosed_ker (w1.denseDomain v)
#print axioms bandWords
end SpectralTransfer

end

-- Lines.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 300000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {δ : ℝ} {h : Fin n → ℝ}

def pathZone (h d : Fin n → ℝ) : Set ℂ := {z | Good fun i => h i-z.re*d i}
theorem pathOpen (h d : Fin n → ℝ) : IsOpen (pathZone h d) := by
  have eq : pathZone h d =
      (⋂ i, {z : ℂ | 0 < h i-z.re*d i}) ∩
      (⋂ i, ⋂ j, {z : ℂ | i < j → h i-z.re*d i < h j-z.re*d j}) := by
    ext z
    simp only [pathZone,Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun a => ⟨a.pos,fun _ _ hij => a.mono hij⟩,fun a => ⟨a.1,fun i j => a.2 i j⟩⟩
  rw [eq]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite; intro i; exact isOpen_lt continuous_const (by fun_prop)
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases e : i < j
  · simp only [e,true_implies]; exact isOpen_lt (by fun_prop) (by fun_prop)
  simp [e]

theorem pathConnected (h d : Fin n → ℝ) : IsPreconnected (pathZone h d) := by
  have m {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
      (hx : 0 < x) (hy : 0 < y) : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      simpa [← h,he] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  have cv : Convex ℝ (pathZone h d) := by
    intro z hz w hw a b ha hb e
    have f (i) : h i - (a • z + b • w).re*d i =
        a*(h i-z.re*d i) + b*(h i-w.re*d i) := by
      rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
      linear_combination -(h i)*e
    constructor
    · intro i; rw [f]; exact m ha hb e (hz.pos i) (hw.pos i)
    intro i j hij
    dsimp only
    rw [f,f,← sub_pos]
    linarith only [m ha hb e (sub_pos.mpr (hz.mono hij)) (sub_pos.mpr (hw.mono hij))]
  exact cv.isPreconnected

def chain (T : Hierarchy C) (l : Fin n → T.labels.carrier) (p : Points n)
    (h : Fin n → ℝ) := List.ofFn fun i => (⟨l i,p i,h i⟩ : Letter T)

theorem chainAbove (l : Fin n → T.labels.carrier) (p : Points n) (hh : Good h) :
    above (chain T l p h) := by
  constructor
  · rw [ordered,chain,List.pairwise_ofFn]; exact hh.mono
  rw [chain,List.forall_mem_ofFn_iff]; exact hh.pos

def travel (p : Points n) (d : Fin n → ℝ) (z : ℂ) : Points n :=
  WithLp.toLp 2 fun i => p i + pureTime (z.im*d i)

theorem travelLine (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (d : Fin n → ℝ) {z : ℂ} (hz : z ∈ pathZone h d)
    (hs : ∀ᶠ a : ℝ in 𝓝 0, annihilates A δ (chain T l p (fun i => h i-a*d i))) :
    annihilates A δ (chain T l (travel p d z) (fun i => h i-z.re*d i)) := by
  let s : Letter T → ℝ := fun a => Function.extend h d (fun _ => 0) a.h
  let v := chain T l p h
  have eq (u : ℂ) : v.map (along s u) =
      chain T l (travel p d u) (fun i => h i-u.re*d i) := by
    unfold v chain
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [along,s,hh.mono.injective.extend_apply,travel]
  have hv (u) (hu : u ∈ pathZone h d) : above (v.map (along s u)) := by
    rw [eq]
    exact chainAbove l _ hu
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  let J := A.energyMomentum.projection (band δ)
  unfold annihilates
  rw [← eq z]
  apply ext_inner_left ℂ
  intro w
  have ai := curveAnalytic S v s (pathOpen h d) hv (ContinuousLinearMap.adjoint J w)
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa using ha
  have he : Set.EqOn
      (fun u => inner ℂ (ContinuousLinearMap.adjoint J w) (sharp A (v.map (along s u))))
      (fun _ => (0:ℂ)) (pathZone h d) := by
    apply ai.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (pathConnected h d) h0
    apply lim.frequently
    apply Eventually.frequently
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with a ha
    have ep : travel p d a = p := by ext i; simp [travel,pureTime]
    rw [ContinuousLinearMap.adjoint_inner_left,eq,ep,Complex.ofReal_re]
    change inner ℂ w (J _) = 0
    rw [show J (sharp A (chain T l p (fun i => h i-a*d i))) = 0 from ha,inner_zero_right]
  rw [inner_zero_right]
  exact (ContinuousLinearMap.adjoint_inner_left J _ w).symm.trans (he hz)

def basePoints (p : Points n) : Points n := WithLp.toLp 2 (fun i => eraseTime (p i))

theorem realSites (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h)
    (hs : ∀ g, Good g → annihilates A δ (chain T l (basePoints p) g)) :
    annihilates A δ (chain T l p h) := by
  let d := fun i => time (p i)
  have hm : Complex.I ∈ pathZone h d := by simpa [pathZone] using hh
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  have ev : ∀ᶠ a : ℝ in 𝓝 0, (a:ℂ) ∈ pathZone h d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen h d).mem_nhds (by simpa using h0))
  have he : travel (basePoints p) d Complex.I = p := by
    ext i j
    by_cases e : j = timeAxis <;> simp [travel,basePoints,d,time,eraseTime,pureTime,e]
  have a := travelLine S l (basePoints p) hh d hm (δ := δ) (by
    filter_upwards [ev] with a ha
    exact hs _ ha)
  simpa [he] using a
#print axioms realSites
end SpectralTransfer

end

-- Slab.lean
noncomputable section



open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {n : ℕ} {δ a b τ : ℝ} {h : Fin n → ℝ}

def inTimes (a b : ℝ) (v : PositiveWord C) :=
  ∀ p ∈ v.w.val, time p.1 ∈ Set.Ioo a b

abbrev SlabWord (C : WilsonFamily G) (a b : ℝ) :=
  {v : PositiveWord C // chronological v ∧ inTimes a b v}

def place (p : Spacetime) (s : ℝ) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then s else p i

@[simp] theorem placeTime (p : Spacetime) (s : ℝ) : time (place p s) = s := by
  simp [place,time]

theorem realize (recT : T.Reconstructed) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (ht : ∀ i, h i ∈ Set.Ioo a b) :
    ∃ v : SlabWord C a b, pointsOf T v.val = chain T l (basePoints p) h := by
  have surj : Function.Surjective (WilsonData.physicalLabel T) :=
    recT.covers.comp recT.represents
  choose t ht' using fun i => surj (l i)
  let f := fun i => (place (p i) (h i),t i)
  have timeF (i) : time (f i).1 = h i := placeTime _ _
  have nd : ((List.ofFn f).map Prod.fst).Nodup := by
    rw [List.map_ofFn,List.nodup_iff_pairwise_ne,List.pairwise_ofFn]
    intro i j hij eq
    have he := congrArg time eq
    simp only [Function.comp_apply,timeF] at he
    exact (hh.mono hij).ne he
  let v : PositiveWord C := ⟨⟨List.ofFn f,nd⟩,by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact lt_of_lt_of_eq (hh.pos i) (timeF i).symm⟩
  have order : chronological v := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [timeF,timeF]; exact hh.mono hij
  have ins : inTimes a b v := by
    change ∀ p ∈ List.ofFn f, time p.1 ∈ Set.Ioo a b
    rw [List.forall_mem_ofFn_iff]
    intro i
    rw [timeF]; exact ht i
  refine ⟨⟨v,order,ins⟩,?_⟩
  change (List.ofFn f).map (encode T) = _
  rw [List.map_ofFn,chain]
  apply congrArg List.ofFn
  funext i
  have e : eraseTime (place (p i) (h i)) = eraseTime (p i) := by
    ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
  simp [encode,f,e,ht',basePoints]

theorem pickTimes (ha : 0 ≤ a) (hb : a < b) (n : ℕ) :
    ∃ g : Fin n → ℝ, Good g ∧ ∀ i, g i ∈ Set.Ioo a b := by
  let u := (b-a)/(n+1:ℝ)
  have hu : 0 < u := div_pos (sub_pos.mpr hb) (by positivity)
  have h₁ (i : Fin n) : a < a + height n i * u :=
    lt_add_of_pos_right _ (mul_pos ((heightGood n).pos i) hu)
  refine ⟨fun i => a + height n i * u,⟨fun i => ha.trans_lt (h₁ i),?_⟩,fun i => ⟨h₁ i,?_⟩⟩
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right ((heightGood n).mono hij) hu) _
  have e : (n+1:ℝ)*u = b-a := mul_div_cancel₀ _ (by positivity)
  have le : height n i < (n+1:ℝ) := by unfold height; exact_mod_cast Nat.add_lt_add_right i.isLt 1
  linarith [mul_lt_mul_of_pos_right le hu]

theorem widen (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (p : Points n)
    (ha : 0 ≤ a) (hb : a < b) (hh : Good h)
    (localGap : ∀ g, Good g → (∀ i, g i ∈ Set.Ioo a b) →
      annihilates A δ (chain T l p g)) :
    annihilates A δ (chain T l p h) := by
  obtain ⟨g,hg,hin⟩ := pickTimes ha hb n
  let d := fun i => g i - h i
  have h1 : (1:ℂ) ∈ pathZone g d := by simpa [pathZone,d] using hh
  have h0 : (0:ℂ) ∈ pathZone g d := by simpa [pathZone] using hg
  have ev : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ pathZone g d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen g d).mem_nhds (by simpa using h0))
  have ev' : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i-t*d i ∈ Set.Ioo a b := by
    rw [eventually_all]
    intro i
    exact (show Continuous fun t : ℝ => g i-t*d i by fun_prop).continuousAt
      (isOpen_Ioo.mem_nhds (by simpa using hin i))
  have eq : travel p d 1 = p := by ext i; simp [travel,pureTime]
  have hlim := travelLine S l p hg d h1 (δ := δ) (by
    filter_upwards [ev,ev'] with t ht ht'
    exact localGap _ ht ht')
  simpa [eq,d] using hlim

theorem slabPhase (S : PhaseSource T x H A) (recT : T.Reconstructed)
    (ha : 0 ≤ a) (hb : a < b)
    (localGap : ∀ v : SlabWord C a b, annihilates A δ (pointsOf T v.val)) :
    SelectedPhaseDecayBound A δ := by
  apply bandWords S
  intro n l r hr p
  have good : Good (fun i => r * height n i) :=
    ⟨fun i => mul_pos hr ((heightGood n).pos i),
      fun _ _ hij => mul_lt_mul_of_pos_left ((heightGood n).mono hij) hr⟩
  apply realSites S l p good
  intro k hk
  apply widen S l _ ha hb hk
  intro g hg hi
  obtain ⟨v,e⟩ := realize recT l p hg hi
  rw [← e]
  exact localGap v

theorem slabTransfer (recT : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (ht : 0 < τ)
    (mix : MixedDecayBound T D (fun v : SlabWord C a b => v.val) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (fun v : SlabWord C a b => v.val) (fun v => v.property.1)
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply slabPhase (P.source T.selected) recT ha hb
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand recT L ht mix v T.selected)

theorem continuumSlab {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b) (ht : 0 < τ)
    (mix : MixedDecayBound T D (fun v : SlabWord C a b => v.val) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact slabTransfer c.reconstruction P c.adjoints ha hb ht mix
#print axioms continuumSlab
end SpectralTransfer

end

-- Propagation.lean
noncomputable section


open YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {E : Type} [NormedAddCommGroup E] {H : HilbertSpace}

def jump (d : ℝ) (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | k+1 => fun x => jump d f k (x+d) - jump d f k x

theorem jumpSucc (d : ℝ) (f : ℝ → E) (k : ℕ) (x : ℝ) :
    jump d f (k+1) x = jump d f k (x+d) - jump d f k x := rfl

theorem jumpZero (d : ℝ) (f : ℝ → E) (k : ℕ) (x : ℝ)
    (h : ∀ j : ℕ, j ≤ k → f (x+j*d) = 0) : jump d f k x = 0 := by
  induction k generalizing x with
  | zero => simpa [jump] using h 0 le_rfl
  | succ k ih =>
    rw [jumpSucc,ih (x+d),ih x,sub_zero]
    · exact fun j hj => h j (by omega)
    · intro j hj
      rw [show x+d+j*d = x+↑(j+1)*d by push_cast; ring]
      exact h (j+1) (by omega)

theorem jumpGrow {d x C : ℝ} {f : ℝ → E} {m : ℕ}
    (hc : 0 ≤ C) (h : ∀ y, ‖jump d f m y‖ ≤ C)
    (hs : ∀ j : ℕ, j ≤ m → f (x+j*d) = 0) (j k : ℕ) (hk : k ≤ m) :
    ‖jump d f k (x+j*d)‖ ≤ 2^j * C := by
  induction j generalizing k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    rw [jumpZero d f k x (fun i hi => hs i (hi.trans hk)),norm_zero]
    exact hc
  | succ j ih =>
    rcases hk.eq_or_lt with rfl|hlt
    · exact (h _).trans (le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num)))
    have e := norm_add_le (jump d f (k+1) (x+j*d)) (jump d f k (x+j*d))
    have hm := e.trans (add_le_add (ih _ hlt) (ih _ hlt.le))
    rw [jump,sub_add_cancel] at hm
    rw [Nat.cast_succ,show x+((j:ℝ)+1)*d = x+j*d+d by ring,pow_succ]
    exact hm.trans_eq (by ring)

def SmallJumps (f : ℝ → E) :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ d : ℝ, m*|d| ≤ ρ →
    ∀ x, ‖jump d f m x‖ ≤ (1/8:ℝ)^m*C

theorem advanceZero {f : ℝ → E} {ρ C : ℝ}
    (hc : 0 ≤ C) (h : ∀ (m : ℕ), 0 < m → ∀ d : ℝ, m*|d| ≤ ρ →
      ∀ x, ‖jump d f m x‖ ≤ (1/8:ℝ)^m*C)
    (x t : ℝ) (ht : |t| ≤ ρ)
    (hs : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → f (x+u*t) = 0) :
    f (x+2*t) = 0 := by
  have lim : Tendsto (fun m : ℕ => (1/2:ℝ)^m*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : (m:ℝ)*|t/m| ≤ ρ := by
    rw [abs_div,abs_of_pos pm,mul_div_cancel₀ _ pm.ne']
    exact ht
  have e : ∀ j : ℕ, j ≤ m → f (x+j*(t/m)) = 0 := by
    intro j hj
    rw [show j*(t/m) = (j/(m:ℝ))*t by ring]
    exact hs _ ⟨by positivity,(div_le_one pm).mpr (by exact_mod_cast hj)⟩
  have b := jumpGrow (by positivity) (h m hm _ hd) e (2*m) 0 (Nat.zero_le _)
  rw [jump,Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*m*(t/m) = 2*t by field_simp,pow_mul,
    ← mul_assoc,← mul_pow,show (2:ℝ)^2*(1/8) = 1/2 by norm_num] at b
  exact b

theorem propagate {f : ℝ → E} (small : SmallJumps f)
    (h : ∀ᶠ u in 𝓝 (0:ℝ), f u = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨ρ,C,hρ,hc,jumpH⟩ := small
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
  let a := min (r/2) ρ
  have ha : 0 < a := lt_min (half_pos hr) hρ
  have step (m : ℕ) (u : ℝ) (hu : |u| ≤ (m+1:ℝ)*a) : f u = 0 := by
    induction m generalizing u with
    | zero =>
      apply hs
      rw [Real.dist_eq,sub_zero]
      simp only [Nat.cast_zero,zero_add,one_mul] at hu
      exact (hu.trans (min_le_left _ _)).trans_lt (by linarith)
    | succ m ih =>
      let y := (m:ℝ)/(m+2)*u
      let t := u/(m+2)
      have hp : 0 < (m:ℝ)+2 := by positivity
      have ht : |t| ≤ a := by
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
        rw [Nat.cast_succ] at hu
        exact hu.trans_eq (by ring)
      have hy : |y| ≤ m*a := by
        rw [show y = (m:ℝ)*t by unfold y t; ring,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      rw [show u = y+2*t by unfold y t; field_simp]
      apply advanceZero hc jumpH _ _ (ht.trans (min_le_right _ _))
      intro b hb
      apply ih
      apply (abs_add_le _ _).trans
      rw [abs_mul b,abs_of_nonneg hb.1]
      have := mul_le_of_le_one_left (abs_nonneg t) hb.2
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (|x|/a)
  exact step m x (by linarith [(div_lt_iff₀ ha).mp hm])
#print axioms propagate
end SpectralTransfer

end

-- Frequency.lean
noncomputable section


open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 350000
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

def phaseFactor (b : Spacetime) (t : ℝ) (p : Spacetime) :=
  Complex.exp ((inner ℝ p (t • b) : ℂ) * Complex.I)

theorem phaseAdd (b : Spacetime) (s t : ℝ) (p : Spacetime) :
    phaseFactor b (s+t) p = phaseFactor b s p * phaseFactor b t p := by
  simp [phaseFactor,add_smul,inner_add_right,add_mul,Complex.exp_add]

@[simp] theorem phaseNorm (b : Spacetime) (t : ℝ) (p : Spacetime) :
    ‖phaseFactor b t p‖ = 1 := by simp [phaseFactor,Complex.norm_exp]

def freq (b : Spacetime) (d : ℝ) (m : ℕ) (p : Spacetime) :=
  (phaseFactor b d p - 1)^m

theorem freqNorm (b : Spacetime) (d : ℝ) (m : ℕ) (p : Spacetime) :
    ‖freq b d m p‖ ≤ 2^m := by
  rw [freq,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [phaseNorm,norm_one]; norm_num)

def mode (b : Spacetime) (d : ℝ) (m : ℕ) (x : ℝ) (p : Spacetime) :=
  phaseFactor b x p * freq b d m p

theorem modeNext (b : Spacetime) (d : ℝ) (m : ℕ) (x : ℝ) (p : Spacetime) :
    mode b d (m+1) x p = mode b d m (x+d) p - mode b d m x p := by
  unfold mode freq
  rw [phaseAdd,pow_succ]
  ring

theorem modeInt (μ : Measure Spacetime) [IsFiniteMeasure μ] (b : Spacetime) (d : ℝ)
    (m k : ℕ) (x y : ℝ) :
    Integrable (fun p => conj (mode b d m x p)*mode b d k y p) μ := by
  apply (integrable_const (μ := μ) ((2:ℝ)^m * 2^k)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold mode freq phaseFactor; fun_prop
  filter_upwards with p
  simp only [norm_mul,RCLike.norm_conj,mode,phaseNorm,one_mul]
  exact mul_le_mul (freqNorm _ _ _ _) (freqNorm _ _ _ _) (norm_nonneg _) (by positivity)

def plane (Q : WightmanTheory H Λ) (v : H.carrier) (b : Spacetime) (x : ℝ) :=
  Q.translations.operator (x • b) v

theorem planePair (w0 : Q.W0) (v : H.carrier) (b : Spacetime) (x y : ℝ) :
    inner ℂ (plane Q v b x) (plane Q v b y) =
      ∫ p, conj (phaseFactor b x p)*phaseFactor b y p ∂Q.energyMomentum.diagonal v := by
  let U : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(Q.translations.operator (x • b)).toLinearMap,Q.translations.unitary _⟩
  have e : plane Q v b y = U (Q.translations.operator ((y-x) • b) v) := by
    change Q.translations.operator (y • b) v =
      Q.translations.operator (x • b) (Q.translations.operator _ v)
    rw [← ContinuousLinearMap.comp_apply,Q.translations.add,← add_smul,add_sub_cancel]
  rw [e,show plane Q v b x = U v from rfl,U.inner_map_map,← w0.spectralRepresentation,charFun_apply]
  apply integral_congr_ae
  filter_upwards with p
  unfold phaseFactor
  rw [← Complex.exp_conj,← Complex.exp_add,sub_smul,inner_sub_right]
  simp
  ring_nf

theorem jumpPair (w0 : Q.W0) (v : H.carrier) (b : Spacetime) (d : ℝ) (m k : ℕ)
    (x y : ℝ) :
    inner ℂ (jump d (plane Q v b) m x) (jump d (plane Q v b) k y) =
      ∫ p, conj (mode b d m x p)*mode b d k y p ∂Q.energyMomentum.diagonal v := by
  induction m generalizing x with
  | zero =>
    induction k generalizing y with
    | zero => simpa [jump,mode,freq] using planePair w0 v b x y
    | succ k ih =>
      rw [jumpSucc,inner_sub_right,ih,ih,← integral_sub (modeInt _ _ _ _ _ _ _) (modeInt _ _ _ _ _ _ _)]
      apply integral_congr_ae
      filter_upwards with p
      rw [modeNext,mul_sub]
  | succ m ih =>
    rw [jumpSucc,inner_sub_left,ih,ih,← integral_sub (modeInt _ _ _ _ _ _ _) (modeInt _ _ _ _ _ _ _)]
    apply integral_congr_ae
    filter_upwards with p
    rw [modeNext,map_sub,sub_mul]

theorem jumpNorm (w0 : Q.W0) (v : H.carrier) (b : Spacetime) (d : ℝ) (m : ℕ)
    (x : ℝ) :
    ‖jump d (plane Q v b) m x‖^2 =
      ∫ p, ‖freq b d m p‖^2 ∂Q.energyMomentum.diagonal v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← show inner ℂ (jump d (plane Q v b) m x) (jump d (plane Q v b) m x) =
      (‖jump d (plane Q v b) m x‖:ℂ)^2 from inner_self_eq_norm_sq_to_K _,jumpPair w0,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm,Complex.mul_conj',mode,norm_mul,phaseNorm,one_mul,Complex.ofReal_pow]
#print axioms jumpNorm
end SpectralTransfer

end

-- Damping.lean
noncomputable section


open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 330000
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem coneNorm {p : Spacetime} (hp : p ∈ forwardCone) : ‖p‖ ≤ 2*time p := by
  change ‖spatial p‖ ≤ time p at hp
  have he : ‖p‖^2 = ‖spatial p‖^2 + time p ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    rw [Fin.sum_univ_castSucc]
    simp [spatial,time]; rfl
  nlinarith [norm_nonneg (spatial p),pow_le_pow_left₀ (norm_nonneg _) hp 2,
    norm_nonneg p]

theorem phaseStep (b : Spacetime) (d : ℝ) {p : Spacetime} (hp : p ∈ forwardCone) :
    ‖phaseFactor b d p - 1‖ ≤ 4*|d| *‖b‖*time p := by
  let z := (inner ℝ p (d • b) : ℂ)*Complex.I
  have hn : ‖phaseFactor b d p - 1‖ ≤ 2*‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact Complex.norm_exp_sub_one_le h
    exact (norm_sub_le _ _).trans (by rw [phaseNorm,norm_one]; linarith)
  have m := norm_inner_le_norm p (d • b) (𝕜 := ℝ)
  dsimp only [z] at hn
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real] at hn
  rw [norm_smul,Real.norm_eq_abs d] at m
  have k := mul_le_mul_of_nonneg_right (coneNorm hp) (mul_nonneg (abs_nonneg d) (norm_nonneg b))
  exact hn.trans (by nlinarith only [m,k])

def radiusFor (b : Spacetime) (c : ℝ) := c / (1024*(‖b‖+1))
theorem radiusPos (b : Spacetime) {c : ℝ} (hc : 0 < c) : 0 < radiusFor b c := by
  unfold radiusFor; positivity

theorem freqDamp (b : Spacetime) {c : ℝ} (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : m*|d| ≤ radiusFor b c)
    {p : Spacetime} (hp : p ∈ forwardCone) :
    ‖freq b d m p‖^2 ≤ ((1/128:ℝ)^m)^2 * Real.exp (c*time p) := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have tp : 0 ≤ time p := (norm_nonneg _).trans (show ‖spatial p‖ ≤ time p from hp)
  have aux : 4*|d| *‖b‖ ≤ (1/128:ℝ)*(c/(2*m)) := by
    unfold radiusFor at hd
    rw [le_div_iff₀ (by positivity)] at hd
    field_simp
    nlinarith only [hd,mul_nonneg pm.le (abs_nonneg d)]
  have e := (phaseStep b d hp).trans (mul_le_mul_of_nonneg_right aux tp)
  let u := c/(2*m)*time p
  have est : ‖phaseFactor b d p-1‖ ≤ (1/128:ℝ)*Real.exp u := by
    rw [mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by norm_num))
  rw [freq,norm_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) est m) 2).trans
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  have h : (↑(2:ℕ):ℝ)*((m:ℝ)*u) = c*time p := by unfold u; push_cast; field_simp
  rw [h]

theorem expSlabInt (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) (c : ℝ) :
    Integrable (fun p => Real.exp (c*time p)) (μ.restrict (slab n)) := by
  refine (integrable_const (μ := μ.restrict (slab n)) (Real.exp (|c| * n))).mono'
    (Real.continuous_exp.comp (continuous_const.mul timeCont)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) (slabMeas n)] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem planeBound (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    {c : ℝ} (hc : 0 < c) (ho : (c:ℂ) ∈ o.U) (b : Spacetime)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : m*|d| ≤ radiusFor b c) (x : ℝ) :
    ‖jump d (plane Q v b) m x‖ ≤ (1/128:ℝ)^m * Real.sqrt (‖v‖*‖o.V c‖) := by
  let μ := Q.energyMomentum.diagonal v
  let k := (1/128:ℝ)^m
  have hi : Integrable (fun p => ‖freq b d m p‖^2) μ := by
    apply (integrable_const (μ := μ) (((2:ℝ)^m)^2)).mono'
    · apply Continuous.aestronglyMeasurable
      unfold freq phaseFactor
      fun_prop
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (freqNorm _ _ _ _) _
  have hl := tendsto_setIntegral_of_monotone slabMeas slabMono
    (hi.integrableOn (s := ⋃ n, slab n))
  rw [slabAll,setIntegral_univ] at hl
  have hr := (Complex.continuous_re.tendsto _).comp
    ((slabLimit Q.energyMomentum v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := o.V c)))
  have e : (∫ p, ‖freq b d m p‖^2 ∂μ) ≤ k^2*(inner ℂ v (o.V c)).re := by
    apply le_of_tendsto_of_tendsto' hl (hr.const_mul (k^2))
    intro n
    dsimp only [Function.comp_apply]
    rw [orbitCutMember w0 o n ho,← integral_const_mul]
    apply integral_mono_ae hi.integrableOn ((expSlabInt _ n _).const_mul _)
    filter_upwards [ae_restrict_of_ae (s := slab n) (coneSupport w0 v)] with p hp
    exact freqDamp b hc hm hd hp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [jumpNorm w0,mul_pow,Real.sq_sqrt (by positivity)]
  exact e.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (norm_inner_le_norm _ _)) (sq_nonneg _))
#print axioms planeBound
end SpectralTransfer

end

-- Suffix.lean
noncomputable section


open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem jumpMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (J : H.carrier →L[ℂ] E) (f : ℝ → H.carrier) (d : ℝ) (m : ℕ) (x : ℝ) :
    jump d (fun t => J (f t)) m x = J (jump d f m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [jumpSucc,ih,ih,jumpSucc,map_sub]

theorem jumpGram {f g u : ℝ → H.carrier}
    (eq : ∀ y x, inner ℂ (f y) (f x) = inner ℂ (g y) (u x))
    (d : ℝ) (m k : ℕ) (y x : ℝ) :
    inner ℂ (jump d f m y) (jump d f k x) =
      inner ℂ (jump d g m y) (jump d u k x) := by
  induction m generalizing y with
  | zero =>
    induction k generalizing x with
    | zero => exact eq _ _
    | succ k ih => rw [jumpSucc d f k,jumpSucc d u k,inner_sub_right,inner_sub_right,ih,ih]
  | succ m ih => rw [jumpSucc d f m,jumpSucc d g m,inner_sub_left,inner_sub_left,ih,ih]

theorem jumpCost {g : ℝ → H.carrier} {M : ℝ} (h : ∀ x, ‖g x‖ ≤ M)
    (d : ℝ) (m : ℕ) (x : ℝ) : ‖jump d g m x‖ ≤ 2^m*M := by
  induction m generalizing x with
  | zero => simpa [jump] using h x
  | succ m ih =>
    rw [jump,pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add (ih (x+d)) (ih x)).trans_eq (by ring))

theorem suffixSmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w0 : Q.W0) (J : H.carrier →L[ℂ] E)
    {v : H.carrier} (o : Orbit Q v) {c : ℝ} (hc : 0 < c) (ho : (c:ℂ) ∈ o.U)
    (b : Spacetime) {f g : ℝ → H.carrier}
    (eq : ∀ y x, inner ℂ (f y) (f x) = inner ℂ (g y) (plane Q v b x))
    {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) :
    SmallJumps (fun t => J (f t)) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  let K := Real.sqrt (‖v‖*‖o.V c‖)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨radiusFor b c,‖J‖*Real.sqrt (M*K),radiusPos b hc,by positivity,?_⟩
  intro m hn d hd x
  have est : ‖jump d f m x‖^2 ≤ ((1/8:ℝ)^m*Real.sqrt (M*K))^2 := by
    have hi := jumpGram (H := H) eq d m m x x
    have he := (Complex.re_le_norm _).trans
      (norm_inner_le_norm (jump d g m x) (jump d (plane Q v b) m x) (𝕜 := ℂ))
    rw [← hi,show (inner ℂ (jump d f m x) (jump d f m x)).re = ‖jump d f m x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at he
    apply he.trans
    apply (mul_le_mul (jumpCost (H := H) hb d m x) (planeBound w0 o hc ho b hn hd x)
      (norm_nonneg _) (by positivity)).trans
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm m,pow_mul]
    change 2^m*M*((1/128:ℝ)^m*K) ≤ _
    rw [mul_mul_mul_comm,← mul_pow]
    norm_num
  rw [jumpMap]
  refine (J.le_opNorm _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp est) (norm_nonneg _)

theorem suffixZero (w0 : Q.W0) (J : H.Operator)
    {v : H.carrier} (o : Orbit Q v) {c : ℝ} (hc : 0 < c) (ho : (c:ℂ) ∈ o.U)
    (b : Spacetime) {f g : ℝ → H.carrier}
    (eq : ∀ y x, inner ℂ (f y) (f x) = inner ℂ (g y) (plane Q v b x))
    {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), J (f t) = 0) (x : ℝ) : J (f x) = 0 :=
  propagate (suffixSmall w0 J o hc ho b eq hb) h x
#print axioms suffixZero
end SpectralTransfer

end

-- Uniform.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 280000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def tagged (v w : List (Letter T)) : List (Letter T × Bool) :=
  v.map (fun a => (a,false)) ++ w.map (fun a => (a,true))

def slidePart (b : Spacetime) (u : Letter T × Bool) :=
  if u.2 then move b u.1 else u.1

def taggedTurn (A : WightmanTheory H T.labels) (u : Letter T × Bool) :=
  (turn A u.1,u.2)

theorem taggedGram (A : WightmanTheory H T.labels) (v w : List (Letter T)) (b : Spacetime) :
    ((tagged v w).reverse.map (taggedTurn A) ++ tagged v w).map (slidePart b) =
    gramList A (v ++ w.map (move b)) (v ++ w.map (move b)) := by
  have ht : slidePart (T := T) b ∘ taggedTurn A = turn A ∘ slidePart b := by
    funext u; cases u with
    | mk a tag => cases tag <;> rfl
  have he : (tagged v w).map (slidePart b) = v ++ w.map (move b) := by
    simp [tagged,List.map_map,Function.comp_def,slidePart]
  rw [List.map_append,List.map_map,ht,← List.map_map,List.map_reverse,he]
  rfl

theorem uniformSuffix (S : PhaseSource T x H A) (v w : List (Letter T))
    (hv : ∀ b, above (v ++ w.map (move b))) :
    ∃ B : ℝ, ∀ b, ‖sharp A (v ++ w.map (move b))‖ ≤ B := by
  let L := (tagged v w).reverse.map (taggedTurn A) ++ tagged v w
  let l := fun i => (L.get i).1.l
  let h := fun i => (L.get i).1.h
  have ht (b : Spacetime) (i) : (slidePart b (L.get i)).h = h i := by
    unfold slidePart; split <;> rfl
  have hl (b : Spacetime) (i) : (slidePart b (L.get i)).l = l i := by
    unfold slidePart; split <;> rfl
  have hh : StrictMono h := by
    have h0 : ordered (L.map (slidePart 0)) := by
      unfold L; rw [taggedGram]; exact gramOrder (hv _) (hv _)
    rw [ordered,List.pairwise_map] at h0
    intro i j hij
    rw [← ht 0 i,← ht 0 j]
    exact List.pairwise_iff_get.mp h0 i j hij
  obtain ⟨B,_,hb⟩ := lineBound S l hh (show Complex.I ∈ upper by simp [upper])
  refine ⟨Real.sqrt B,fun b => ?_⟩
  let p : Points L.length := WithLp.toLp 2 fun i => (slidePart b (L.get i)).y
  have he : inner ℂ (sharp A (v ++ w.map (move b))) (sharp A (v ++ w.map (move b))) =
      lineWave S l h Complex.I p := by
    rw [sharpGram S (hv b) (hv b),← taggedGram,← sampleValue]
    change sample S L (slidePart b) = _
    simp only [sample,stamp,ht,hl]
    rfl
  have hle := hb.self_of_nhds p
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hle
  simpa using Real.sqrt_le_sqrt hle
#print axioms uniformSuffix
end SpectralTransfer

end

-- Recut.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {v w : List (Letter T)} {a : Letter T} {δ : ℝ}

theorem turnTwice (S : PhaseSource T x H A) (r : T.Reconstructed)
    (ad : D.AdjointOn T) : Function.Involutive (turn A) := by
  have e (l : T.labels.carrier) : A.adjointLabel (A.adjointLabel l) = l := by
    have h : Function.Surjective (WilsonData.physicalLabel T) := r.covers.comp r.represents
    obtain ⟨u,rfl⟩ := h l
    rw [S.commonAdjoint,← ad.respects,← ad.respects,D.star_involutive u]
  intro u
  simp [turn,e]

theorem appendAbove : above (v ++ w) ↔
    above v ∧ above w ∧ ∀ a ∈ v, ∀ b ∈ w, a.h < b.h := by
  simp only [above,ordered,List.pairwise_append,List.mem_append]
  grind

theorem appendMove (h : above (v ++ w)) (b : Spacetime) :
    above (v ++ w.map (move b)) := by
  obtain ⟨hv,hw,hh⟩ := appendAbove.mp h
  refine appendAbove.mpr ⟨hv,moveAbove hw b,?_⟩
  intro a ha u hu
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
  exact hh a ha d hd

theorem middle {t : ℝ} (ht : 0 < t) (hv : ∀ x ∈ v, x.h < t) :
    ∃ c : ℝ, 0 < c ∧ c < t ∧ ∀ x ∈ v, x.h < c := by
  induction v with
  | nil => exact ⟨t/2,half_pos ht,half_lt_self ht,by simp⟩
  | cons u v ih =>
    obtain ⟨c,hc,hct,hv'⟩ := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
    obtain ⟨s,hs,hst⟩ := exists_between (max_lt hct (hv u (by simp)))
    obtain ⟨hcs,hus⟩ := max_lt_iff.mp hs
    exact ⟨s,hc.trans hcs,hst,by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact hus
      · exact (hv' x h).trans hcs⟩

theorem cutExists (h : above (v ++ a::w)) :
    ∃ c : ℝ, 0 < c ∧ (∀ u ∈ v, u.h < c) ∧ ∀ u ∈ a::w, c < u.h := by
  obtain ⟨_,hw,hb⟩ := appendAbove.mp h
  obtain ⟨c,hc,hca,he⟩ := middle (hw.2 a (by simp)) (v := v) fun u hu => hb u hu a (by simp)
  refine ⟨c,hc,he,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with h|h
  · exact h.symm ▸ hca
  exact hca.trans ((List.pairwise_cons.mp hw.1).1 u h)

def prefixBra (A : WightmanTheory H T.labels) (v : List (Letter T)) (c : ℝ) :=
  (v.map (upBy (-c))).reverse.map (turn A) ++ v.map (upBy c)

theorem lowerAbove (hw : above w) {c : ℝ} (hr : ∀ u ∈ w, c < u.h) :
    above (w.map (upBy (-c))) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hw.1.imp fun h => by simpa [upBy] using h
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  simpa [upBy,← sub_eq_add_neg] using hr u hu

theorem braAbove (A : WightmanTheory H T.labels) (h : above (v ++ w))
    {c : ℝ} (hc : 0 < c) (hl : ∀ u ∈ v, u.h < c) (b : Spacetime) :
    above (prefixBra A v c ++ (w.map (upBy c)).map (move b)) := by
  have e : (v.map (upBy c) ++ (w.map (upBy c)).map (move b)) =
      (v ++ w.map (move b)).map (upBy c) := by
    simp only [List.map_append,List.map_map]
    rfl
  rw [prefixBra,List.append_assoc,e]
  refine appendAbove.mpr ⟨⟨?_,?_⟩,upAbove (appendMove h b) hc.le,?_⟩
  · rw [ordered,List.pairwise_map,List.pairwise_reverse,List.pairwise_map]
    exact (appendAbove.mp h).1.1.imp (by intro i j hij; simp [turn,upBy]; linarith)
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    change 0 < -(u.h + -c)
    linarith [hl u hu]
  intro x hx y hy
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  change -(u.h + -c) < q.h+c
  linarith [(appendAbove.mp h).1.2 u hu,(appendMove h b).2 q hq]

theorem recutList (inv : Function.Involutive (turn A)) (v w : List (Letter T))
    (c : ℝ) (b d : Spacetime) :
    (gramList A (v ++ w.map (move b)) (v ++ w.map (move d))).map (upBy (-c)) =
      gramList A (prefixBra A v c ++ (w.map (upBy c)).map (move b))
        ((w.map (upBy (-c))).map (move d)) := by
  have e : turn A ∘ turn A = id := funext inv
  have a : upBy (-c) ∘ turn A = turn A ∘ upBy c := by
    funext u; simp [turn,upBy,add_comm]
  simp only [gramList,prefixBra,List.reverse_append,List.map_append,← List.map_reverse,
    List.reverse_reverse,List.map_map,List.append_assoc]
  simp only [← Function.comp_assoc,e,a,Function.id_comp]
  rfl

theorem recut (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ w)) {c : ℝ} (hc : 0 < c) (hl : ∀ u ∈ v, u.h < c)
    (hr : ∀ u ∈ w, c < u.h) (b d : Spacetime) :
    inner ℂ (sharp A (v ++ w.map (move b))) (sharp A (v ++ w.map (move d))) =
    inner ℂ (sharp A (prefixBra A v c ++ (w.map (upBy c)).map (move b)))
      (A.translations.operator d (sharp A (w.map (upBy (-c))))) := by
  have low := lowerAbove (appendAbove.mp h).2.1 hr
  rw [← sharpMove S low,sharpGram S (appendMove h b) (appendMove h d),
    ← gramShift S (appendMove h b) (appendMove h d) (-c),
    recutList inv,sharpGram S (braAbove A h hc hl b) (moveAbove low d)]

theorem movingSmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ a::w)) (b : Spacetime) (J : H.carrier →L[ℂ] E) :
    SmallJumps (fun t : ℝ => J (sharp A (v ++ (a::w).map (move (t • b))))) := by
  obtain ⟨c,hc,hl,hr⟩ := cutExists h
  let u := (a::w).map (upBy (-c))
  have low : above u := lowerAbove (appendAbove.mp h).2.1 hr
  let o := walk S low
  have hz : (0:ℂ) ∈ zone u := by
    intro j hj; simpa using low.2 j hj
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, (t:ℂ) ∈ zone u :=
    (Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      ((zoneOpen u).mem_nhds (by simpa using hz))
  obtain ⟨t,ht,ht'⟩ := (h0.and self_mem_nhdsWithin).exists
  obtain ⟨M,hM⟩ := uniformSuffix S _ _ (braAbove A h hc hl)
  let f := fun t : ℝ => sharp A (v ++ (a::w).map (move (t • b)))
  let g := fun t : ℝ =>
    sharp A (prefixBra A v c ++ ((a::w).map (upBy c)).map (move (t • b)))
  exact suffixSmall S.axioms.w0 J o
    (show 0 < t from ht') ht b (f := f) (g := g)
    (fun y x => recut S inv h hc hl hr (y • b) (x • b)) (M := M)
    (fun t => hM (t • b))

theorem freeSuffix (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ a::w)) (b : Spacetime)
    (localGap : ∀ᶠ t : ℝ in 𝓝 0, annihilates A δ (v ++ (a::w).map (move (t • b)))) :
    annihilates A δ (v ++ (a::w).map (move b)) := by
  have e := propagate (movingSmall S inv h b (A.energyMomentum.projection (band δ))) localGap 1
  simpa [annihilates] using e
#print axioms freeSuffix
end SpectralTransfer

end

-- Locality.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 240000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {v w : List (Letter T)} {a b δ τ : ℝ} {U : Set Spacetime}

def flat (a b : ℝ) (v : List (Letter T)) :=
  ∀ q ∈ v, time q.y = 0 ∧ q.h ∈ Set.Ioo a b

def insideBox (U : Set Spacetime) (v : List (Letter T)) :=
  ∀ q ∈ v, q.y ∈ U

abbrev BoxWord (T : Hierarchy C) (a b : ℝ) (U : Set Spacetime) :=
  {u : SlabWord C a b // insideBox U (pointsOf T u.val)}

theorem eraseFlat {p : Spacetime} (hp : time p = 0) : eraseTime p = p := by
  ext i; by_cases hi : i = timeAxis
  · subst i; simp [eraseTime,show p timeAxis = 0 from hp]
  simp [eraseTime,hi]

theorem localWitness (recT : T.Reconstructed) (hv : above v)
    (ht : flat a b v) (hu : insideBox U v) :
    ∃ u : BoxWord T a b U, pointsOf T u.val.val = v := by
  let l := fun i => (v.get i).l
  let p : Points v.length := WithLp.toLp 2 (fun i => (v.get i).y)
  let g := fun i => (v.get i).h
  have hg : Good g :=
    ⟨fun i => hv.2 _ (List.get_mem _ _),fun i j hij => List.pairwise_iff_get.mp hv.1 i j hij⟩
  obtain ⟨u,e⟩ := realize recT l p hg (fun i => (ht _ (List.get_mem _ i)).2)
  have e' : chain T l (basePoints p) g = v := by
    unfold chain
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    change (⟨(v.get i).l,eraseTime (v.get i).y,(v.get i).h⟩ : Letter T) = _
    rw [eraseFlat (ht _ (List.get_mem _ i)).1]
  rw [e'] at e
  exact ⟨⟨u,by rw [e]; exact hu⟩,e⟩

theorem flatMove (hf : flat a b (v ++ w)) {d : Spacetime} (hd : time d = 0) :
    flat a b (v ++ w.map (move d)) := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact hf q (List.mem_append_left _ h)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have h0 := hf u (List.mem_append_right _ hu)
  refine ⟨?_,h0.2⟩
  change time u.y + time d = 0
  rw [h0.1,hd,zero_add]

theorem releaseBy (F : List (Letter T) → Prop)
    (extend : ∀ {v w : List (Letter T)} {q : Letter T}, above (v ++ q::w) → ∀ d : Spacetime,
      (∀ᶠ t : ℝ in 𝓝 0, F (v ++ (q::w).map (move (t • d)))) → F (v ++ (q::w).map (move d)))
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (init : ∀ u, above u → flat a b u → insideBox U u → F u)
    (hv : insideBox U v) (h : above (v ++ w)) (hf : flat a b (v ++ w)) :
    F (v ++ w) := by
  generalize he : w.length = m
  induction m generalizing v w with
  | zero =>
    have hw := List.eq_nil_of_length_eq_zero he
    subst w; exact init _ h hf (by simpa using hv)
  | succ m ih =>
    obtain _ | ⟨q,w⟩ := w
    · simp at he
    simp only [List.length_cons,Nat.succ.injEq] at he
    let d := q.y - p
    have hq : time q.y = 0 := (hf q (by simp)).1
    have hd : time d = 0 := by change time q.y - time p = _; rw [hq,zero,sub_zero]
    have hn : time (-d) = 0 := by change -time d = _; simp [hd]
    have h' := appendMove h (-d)
    have h'' := flatMove hf hn
    let q' := move (-d) q
    let w' := w.map (move (-d))
    have hloc : ∀ᶠ t : ℝ in 𝓝 0, F
        (v ++ (q'::w').map (move (t • d))) := by
      have hm : Continuous (fun t : ℝ => q'.y + t • d) := by fun_prop
      have eq : q'.y = p := by change q.y + -(q.y-p) = _; abel
      filter_upwards [hm.continuousAt (x := 0) (op.mem_nhds (by simpa [eq] using hp))]
        with t ht
      have hz : time (t • d) = 0 := by change t * time d = _; simp [hd]
      have hv' : insideBox U (v ++ [move (t • d) q']) := by
        intro u hu
        rcases List.mem_append.mp hu with h|h
        · exact hv _ h
        rw [List.mem_singleton.mp h]
        exact ht
      have hi := appendMove h' (t • d)
      have hj := flatMove h'' hz
      change above (v ++ (q'::w').map (move (t • d))) at hi
      change flat a b (v ++ (q'::w').map (move (t • d))) at hj
      have e : v ++ (q'::w').map (move (t • d)) =
          (v ++ [move (t • d) q']) ++ w.map (move (t • d) ∘ move (-d)) := by
        simp [w',List.map_map]
      rw [e] at hi hj ⊢
      -- Induct on the number of unconstrained sites, allowing their coordinates to change.
      exact ih hv' hi hj (by simpa using he)
    have res := extend (v := v) (q := q') (w := w') h' d hloc
    have e : move (T := T) d ∘ move (-d) = id := by funext u; simp [move]
    change F (v ++ ((q::w).map (move (-d))).map (move d)) at res
    simpa only [List.map_map,e,List.map_id] using res

theorem releaseSites (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (init : ∀ u, above u → flat a b u → insideBox U u → annihilates A δ u)
    (hv : insideBox U v) (h : above (v ++ w)) (hf : flat a b (v ++ w)) :
    annihilates A δ (v ++ w) := by
  exact releaseBy _ (fun h d => freeSuffix S inv h d) op hp zero init hv h hf
end SpectralTransfer

end

-- Box.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {a b δ τ : ℝ} {U : Set Spacetime}

def boxed (T : Hierarchy C) (a b : ℝ) (U : Set Spacetime) :
    BoxWord T a b U → PositiveWord C := fun v => v.val.val

theorem boxPhase (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (localGap : ∀ v : BoxWord T a b U, annihilates A δ (pointsOf T v.val.val)) :
    SelectedPhaseDecayBound A δ := by
  apply slabPhase S r ha hb
  intro v
  have hf : flat a b (pointsOf T v.val) := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    exact ⟨by simp [encode,eraseTime,time],v.property.2 u hu⟩
  have init (u : List (Letter T)) (hu : above u) (ht : flat a b u) (hi : insideBox U u) :
      annihilates A δ u := by
    obtain ⟨j,e⟩ := localWitness r hu ht hi
    exact e ▸ localGap j
  exact releaseSites S (turnTwice S r ad) op hp zero init (v := []) (w := pointsOf T v.val)
    (by simp [insideBox]) (pointsAbove v.property.1) hf

theorem boxTransfer (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) (mix : MixedDecayBound T D (boxed T a b U) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (boxed T a b U) (fun v => v.val.property.1)
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply boxPhase (P.source T.selected) r ad ha hb op hp zero
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L ht mix v T.selected)

/-- All local token words. The only estimate is at the unselected table. -/
theorem continuumBox {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) (mix : MixedDecayBound T D (boxed T a b U) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact boxTransfer c.reconstruction P c.adjoints ha hb op hp zero ht mix
#print axioms continuumBox
end SpectralTransfer

end

-- Letters.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 250000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {v w : List (Letter T)} {a b δ : ℝ} {U : Set Spacetime}

def leftAct (A : WightmanTheory H T.labels) (r : Width) :
    List (Letter T) → (A.fields.domain →ₗ[ℂ] A.fields.domain)
  | [] => LinearMap.id
  | u::v => (A.fields.field u.l (site r u.y u.h Complex.I)).comp (leftAct A r v)

theorem leftActEq (A : WightmanTheory H T.labels) (r : Width)
    (v w : List (Letter T)) :
    A.fields.vector ((v ++ w).map (smearLetter r)) =
    leftAct A r v (A.fields.vector (w.map (smearLetter r))) := by
  induction v with
  | nil => rfl
  | cons u v ih =>
    rw [List.cons_append,List.map_cons,FieldSystem.vector,ih]; rfl

def relabel (q : Letter T) (l : T.labels.carrier) : Letter T := {q with l := l}

def inSlot (A : WightmanTheory H T.labels) (v w : List (Letter T))
    (q : Letter T) (r : Width) : T.labels.carrier →ₗ[ℂ] H.carrier where
  toFun l := regular A (v ++ relabel q l :: w) r
  map_add' l k := by
    simp only [regular,leftActEq,List.map_cons,smearLetter,relabel,FieldSystem.vector,
      map_add,LinearMap.add_apply,Submodule.coe_add]
  map_smul' c l := by
    simp only [regular,leftActEq,List.map_cons,smearLetter,relabel,FieldSystem.vector,
      map_smul,LinearMap.smul_apply,Submodule.coe_smul,RingHom.id_apply]

def inLab (L : Set T.labels.carrier) (v : List (Letter T)) :=
  ∀ u ∈ v, u.l ∈ L

def admissible (a b : ℝ) (U : Set Spacetime) (v : List (Letter T)) :=
  above v ∧ flat a b v ∧ insideBox U v

theorem changeSlot {q : Letter T} (h : admissible a b U (v ++ q::w))
    (l : T.labels.carrier) : admissible a b U (v ++ relabel q l::w) := by
  simp only [admissible,above,ordered,List.pairwise_append,List.pairwise_cons,
    flat,insideBox,List.forall_mem_append,List.forall_mem_cons,relabel] at h ⊢
  exact h

theorem allLabels (S : PhaseSource T x H A) {L : Set T.labels.carrier}
    (sp : Submodule.span ℂ L = ⊤)
    (init : ∀ u, admissible a b U u → inLab L u → annihilates A δ u)
    (hv : inLab L v) (h : admissible a b U (v ++ w)) :
    annihilates A δ (v ++ w) := by
  induction w generalizing v with
  | nil => exact init _ h (by simpa using hv)
  | cons q w ih =>
    let J := A.energyMomentum.projection (band δ)
    let F := fun n => J.toLinearMap.comp (inSlot A v w q (scaleN n))
    have eq (l) : annihilates A δ (v ++ relabel q l::w) ↔
        Tendsto (fun n => F n l) atTop (𝓝 0) := by
      have lim : Tendsto (fun n => F n l) atTop (𝓝 (J (sharp A (v ++ relabel q l::w)))) :=
        J.continuous.continuousAt.tendsto.comp (sharpLimit S (changeSlot h l).1)
      exact ⟨fun e => by unfold annihilates at e; unfold J at lim; rwa [e] at lim,
        fun e => tendsto_nhds_unique lim e⟩
    apply (eq q.l).mpr
    have hm : q.l ∈ Submodule.span ℂ L := by rw [sp]; trivial
    generalize q.l = l at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      apply (eq y).mp
      have e : v ++ relabel q y::w = (v ++ [relabel q y]) ++ w := by simp
      have a' := changeSlot h y
      rw [e] at a' ⊢
      apply ih _ a'
      rw [inLab,List.forall_mem_append]
      exact ⟨hv,by simp [relabel,hy]⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add,add_zero] using hy.add hz
    | smul c y _ hy => simpa only [map_smul,smul_zero] using hy.const_smul c
#print axioms allLabels
end SpectralTransfer

end

-- Sites.lean
noncomputable section


open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 70000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {a b : ℝ} {U : Set Spacetime} {p q : Fin n → Spacetime}

def placeLetter (T : Hierarchy C) (l : Fin n → T.labels.carrier)
    (p : Fin n → Spacetime) (i : Fin n) : Letter T :=
  ⟨l i,eraseTime (p i),time (p i)⟩

def atSites (T : Hierarchy C) (l : Fin n → T.labels.carrier) (p : Fin n → Spacetime) :=
  List.ofFn (placeLetter T l p)

structure Fits (a b : ℝ) (U : Set Spacetime) (p : Fin n → Spacetime) : Prop where
  times : ∀ i, time (p i) ∈ Set.Ioo a b
  space : ∀ i, eraseTime (p i) ∈ U
  mono : StrictMono (fun i => time (p i))

theorem eraseCont : Continuous eraseTime := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  by_cases h : i = timeAxis <;> simp [h] <;> fun_prop

theorem fitsOpen (op : IsOpen U) (h : Fits a b U p) : ∀ᶠ q in 𝓝 p, Fits a b U q := by
  have t (i : Fin n) : Continuous (fun q : Fin n → Spacetime => time (q i)) :=
    timeCont.comp (continuous_apply i)
  have ht : ∀ᶠ q in 𝓝 p, ∀ i, time (q i) ∈ Set.Ioo a b := by
    rw [eventually_all]
    exact fun i => (t i).continuousAt (isOpen_Ioo.mem_nhds (h.times i))
  have hs : ∀ᶠ q in 𝓝 p, ∀ i, eraseTime (q i) ∈ U := by
    rw [eventually_all]
    exact fun i => (eraseCont.comp (continuous_apply i)).continuousAt (op.mem_nhds (h.space i))
  have hm : ∀ᶠ q in 𝓝 p, ∀ i j, i < j → time (q i) < time (q j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : i < j
    · filter_upwards [(isOpen_lt (t i) (t j)).mem_nhds (h.mono e)] with q hq using fun _ => hq
    simp [e]
  filter_upwards [ht,hs,hm] with q qt qs qm using ⟨qt,qs,fun i j => qm i j⟩

theorem sitesAbove (l : Fin n → T.labels.carrier) (ha : 0 ≤ a) (h : Fits a b U p) :
    above (atSites T l p) := by
  constructor
  · rw [ordered,atSites,List.pairwise_ofFn]
    exact h.mono
  rw [atSites,List.forall_mem_ofFn_iff]
  exact fun i => ha.trans_lt (h.times i).1

def pairTime (p q : Fin n → Spacetime) :=
  fun i => (time (twin flipTime p q i) : ℂ) * Complex.I

def pairSpace (p q : Fin n → Spacetime) :=
  fun i => spatial (twin flipTime p q i)

theorem timeOrder (ha : 0 ≤ a) (hp : Fits a b U p) (hq : Fits a b U q) :
    pairTime p q ∈ Hierarchy.orderedTube (n+n) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [pairTime,twinLeft,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    have e (y) : time (flipTime y) = -time y := by simp [time,flipTime]
    rw [e,e,neg_lt_neg_iff]
    apply hp.mono
    simp only [Fin.lt_def,Fin.val_rev,Fin.val_castAdd] at *
    omega
  · simp only [pairTime,twinLeft,twinRight,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    rw [show ∀ y, time (flipTime y) = -time y by intro y; simp [time,flipTime]]
    exact lt_trans (neg_neg_of_pos (ha.trans_lt (hp.times _).1)) (ha.trans_lt (hq.times _).1)
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hij
    omega
  · simp only [pairTime,twinRight,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    apply hq.mono
    simpa using hij

theorem siteGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (ha : 0 ≤ a) (hp : Fits a b U p) (hq : Fits a b U q) :
    inner ℂ (sharp A (atSites T l p)) (sharp A (atSites T l q)) =
    S.wave (n+n) (pairTime p q) (pairSpace p q) (twin A.adjointLabel l l) := by
  rw [sharpGram S (sitesAbove l ha hp) (sitesAbove l ha hq),gramList,atSites,atSites,
    ← twinList,valueOfFn]
  let u := twin (turn A) (placeLetter T l p) (placeLetter T l q)
  have et : (fun i => stamp (u i)) = pairTime p q := by
    funext i
    cases i using Fin.addCases <;>
      simp [stamp,u,pairTime,turn,placeLetter,time,flipTime,eraseTime,mul_comm]
  have es : (fun i => spatial (u i).y) = pairSpace p q := by
    funext i
    ext j
    cases i using Fin.addCases <;>
      simp [u,pairSpace,turn,placeLetter,spatial,flipTime,eraseTime]
  have el : (fun i => (u i).l) = twin A.adjointLabel l l := by
    funext i
    cases i using Fin.addCases <;> simp [u,placeLetter,turn]
  rw [et,es,el]

theorem pairContinuous (n : ℕ) : Continuous (fun u : (Fin n → Spacetime) × (Fin n → Spacetime) =>
    (pairTime u.1 u.2,pairSpace u.1 u.2)) := by
  have flip : Continuous flipTime := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases h : i = timeAxis <;> simp [h] <;> fun_prop
  have sp : Continuous spatial := by unfold spatial; fun_prop
  have c (i : Fin (n+n)) : Continuous (fun u : (Fin n → Spacetime) × (Fin n → Spacetime) =>
      twin flipTime u.1 u.2 i) := by
    cases i using Fin.addCases <;> simp only [twinLeft,twinRight] <;> fun_prop
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (timeCont.comp (c i))).mul continuous_const
  · apply continuous_pi
    exact fun i => sp.comp (c i)

theorem continuousAtOfGram {α : Type} [TopologicalSpace α] (V : α → H.carrier)
    (p : α) (e : ContinuousAt (fun u => inner ℂ (V u.1) (V u.2)) (p,p)) :
    ContinuousAt V p := by
  apply gramTendsto (H := H)
  · exact e.tendsto.comp (show Tendsto (fun y => (y,y)) (𝓝 p) (𝓝 (p,p)) from
      tendsto_id.prodMk_nhds tendsto_id)
  · exact e.tendsto.comp (show Tendsto (fun y => (p,y)) (𝓝 p) (𝓝 (p,p)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)

theorem sitesCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (ha : 0 ≤ a) (op : IsOpen U) (hp : Fits a b U p) :
    ContinuousAt (fun y => sharp A (atSites T l y)) p := by
  let V := fun y => sharp A (atSites T l y)
  have e : ContinuousAt (fun u => inner ℂ (V u.1) (V u.2)) (p,p) := by
    let E := {u : (Fin n → Spacetime) × (Fin n → Spacetime) | Fits a b U u.1 ∧ Fits a b U u.2}
    have he : E ∈ 𝓝 (p,p) :=
      (continuous_fst.continuousAt.eventually (fitsOpen op hp)).and
        (continuous_snd.continuousAt.eventually (fitsOpen op hp))
    have h : ContinuousOn (fun u => inner ℂ (V u.1) (V u.2)) E :=
      ((S.continuous _ (twin A.adjointLabel l l)).comp (pairContinuous n).continuousOn
        (fun _ h => ⟨timeOrder ha h.1 h.2,Set.mem_univ _⟩)).congr
          (fun _ h => siteGram S l ha h.1 h.2)
    exact h.continuousAt he
  exact continuousAtOfGram (H := H) V p e
#print axioms sitesCont
end SpectralTransfer

end

-- Catalogue.lean
noncomputable section


open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 85000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {a b δ τ : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def Samples (a b : ℝ) (U Y : Set Spacetime) (K : Set C.Token) :=
  {w : Σ n : ℕ, Fin n → (Y × K) // Fits a b U (fun i => (w.2 i).1.val)}

instance samplesCountable [Countable Y] [Countable K] : Countable (Samples a b U Y K) := by
  unfold Samples; infer_instance

namespace Samples
variable (u : Samples a b U Y K)
def sites := fun i => (u.val.2 i).1.val
def tokens := fun i => (u.val.2 i).2.val
def word (ha : 0 ≤ a) : PositiveWord C where
  w := ⟨List.ofFn (fun i => (u.sites i,u.tokens i)),by
    rw [List.map_ofFn,List.nodup_iff_pairwise_ne,List.pairwise_ofFn]
    intro i j hij e
    exact (u.property.mono hij).ne (congrArg time e)⟩
  positive := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ha.trans_lt (u.property.times i).1

theorem ordered (ha : 0 ≤ a) : chronological (u.word ha) := by
  apply List.pairwise_ofFn.mpr
  exact u.property.mono

theorem points (T : Hierarchy C) (ha : 0 ≤ a) :
    pointsOf T (u.word ha) = atSites T (WilsonData.physicalLabel T ∘ u.tokens) u.sites := by
  unfold pointsOf word
  rw [List.map_ofFn]
  rfl
end Samples

def catalogue (ha : 0 ≤ a) (b : ℝ) (U Y : Set Spacetime) (K : Set C.Token) :
    Samples a b U Y K → PositiveWord C := fun u => u.word ha

theorem sampleExtension (S : PhaseSource T x H A) (ha : 0 ≤ a) (op : IsOpen U)
    (dense : Dense Y)
    (tested : ∀ u : Samples a b U Y K, annihilates A δ (pointsOf T (u.word ha)))
    (k : Fin n → K) {p : Fin n → Spacetime} (hp : Fits a b U p) :
    annihilates A δ (atSites T (fun i => WilsonData.physicalLabel T (k i).val) p) := by
  choose q hq hlim using fun i => mem_closure_iff_seq_limit.mp (dense (p i))
  let w := fun j i => q i j
  have he : Tendsto w atTop (𝓝 p) := tendsto_pi_nhds.mpr hlim
  let l := fun i => WilsonData.physicalLabel T (k i).val
  let J := A.energyMomentum.projection (band δ)
  have hv := J.continuous.continuousAt.tendsto.comp
    ((sitesCont S l ha op hp).tendsto.comp he)
  apply tendsto_nhds_unique hv
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually (fitsOpen op hp)] with j hj
  let u : Samples a b U Y K := ⟨⟨n,fun i => (⟨w j i,hq i j⟩,k i)⟩,hj⟩
  have h := tested u
  rw [Samples.points] at h
  exact h.symm

theorem samplePhase (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (tested : ∀ u : Samples a b U Y K, annihilates A δ (pointsOf T (u.word ha))) :
    SelectedPhaseDecayBound A δ := by
  apply boxPhase S r ad ha hb op hp zero
  intro u
  let w := pointsOf T u.val.val
  have hf : flat a b w := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨by simp [encode,eraseTime,time],u.val.property.2 z hz⟩
  have ok : admissible a b U w := ⟨pointsAbove u.val.property.1,hf,u.property⟩
  apply allLabels S sp (v := []) (w := w) _ (by simp [inLab]) ok
  intro v hv hl
  let q := fun i => v.get i
  let y := fun i => place (q i).y (q i).h
  have mem (i) : q i ∈ v := List.get_mem _ _
  have ey (i) : eraseTime (y i) = (q i).y := by
    have e : eraseTime (place (q i).y (q i).h) = eraseTime (q i).y := by
      ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
    exact e.trans (eraseFlat (hv.2.1 _ (mem i)).1)
  have fit : Fits a b U y := by
    constructor
    · intro i; rw [placeTime]; exact (hv.2.1 _ (mem i)).2
    · intro i; rw [ey]; exact hv.2.2 _ (mem i)
    intro i j hij
    simpa only [y,placeTime] using
      (show (q i).h < (q j).h from List.pairwise_iff_get.mp hv.1.1 i j hij)
  choose k hk he using fun i => hl (q i) (mem i)
  have e := sampleExtension S ha op dense tested (fun i => ⟨k i,hk i⟩) fit
  have key : atSites T (fun i => WilsonData.physicalLabel T (k i)) y = v := by
    unfold atSites
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    dsimp only [placeLetter]
    rw [he,ey,placeTime]
  rw [key] at e
  exact e

theorem sampleTransfer (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (ht : 0 < τ) (mix : MixedDecayBound T D (catalogue ha b U Y K) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (catalogue ha b U Y K) (fun u => u.ordered ha)
  let goal (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Z.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply samplePhase (P.source T.selected) r ad ha hb op hp zero dense sp
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L ht mix v T.selected)
#print axioms sampleTransfer
end SpectralTransfer

end

-- Basis.lean
noncomputable section


open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 85000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {a b δ τ : ℝ} {U : Set Spacetime} {R : Maxwell.Reference G} {D : WilsonData R C}

def rationalSites : Set Spacetime :=
  Set.range fun u : Axis → ℚ => WithLp.toLp 2 (fun i => (u i:ℝ))

instance rationalCountable : Countable rationalSites := by
  exact (Set.countable_range (fun u : Axis → ℚ => (WithLp.toLp 2 (fun i => (u i:ℝ)) : Spacetime))).to_subtype

theorem rationalDense : Dense rationalSites := by
  have hd : DenseRange (@WithLp.toLp 2 (Axis → ℝ)) :=
    (show Function.Surjective (@WithLp.toLp 2 (Axis → ℝ)) from
      fun x => ⟨x.ofLp,rfl⟩).denseRange
  have h : DenseRange (fun q : Axis → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Axis => fun a : ℚ => (a : ℝ))
      (fun _ => Rat.denseRange_cast)
  exact hd.comp h (PiLp.continuous_toLp 2 _)

abbrev BasisIndex (T : Hierarchy C) :=
  Σ d : ℕ, Fin (Module.finrank ℂ (T.Field d))

def chooseToken (r : T.Reconstructed) (i : BasisIndex T) : C.Token :=
  Function.surjInv r.represents ⟨i.1,Module.finBasis ℂ (T.Field i.1) i.2⟩

def basisTokens (r : T.Reconstructed) := Set.range (chooseToken r)

instance basisCountable (r : T.Reconstructed) : Countable (basisTokens r) := by
  exact (Set.countable_range (chooseToken r)).to_subtype

theorem tokenSpan (r : T.Reconstructed) :
    Submodule.span ℂ (WilsonData.physicalLabel T '' basisTokens r) = ⊤ := by
  let M := Submodule.span ℂ (WilsonData.physicalLabel T '' basisTokens r)
  apply top_unique
  intro l _
  obtain ⟨⟨d,v⟩,rfl⟩ := r.covers l
  have h : Submodule.span ℂ (Set.range (Module.finBasis ℂ (T.Field d))) ≤
      M.comap (T.toLabel d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨chooseToken r ⟨d,i⟩,Set.mem_range_self _,?_⟩
    unfold WilsonData.physicalLabel chooseToken
    rw [Function.surjInv_eq r.represents]
  rw [Module.Basis.span_eq] at h
  exact h (show v ∈ (⊤ : Submodule ℂ (T.Field d)) from trivial)

theorem continuumSamples {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ)
    (mix : MixedDecayBound T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact sampleTransfer c.reconstruction P c.adjoints ha hb op hp zero rationalDense
    (tokenSpan c.reconstruction) ht mix

#print axioms rationalDense
#print axioms tokenSpan
#print axioms continuumSamples
end SpectralTransfer

end

-- Rates.lean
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

end

-- Forms.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 240000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J]

def entry (T : Hierarchy C) (D : WilsonData R C) (v w : PositiveWord C)
    (h t : ℝ) (z : ℂ) (p : Option T.Character) :=
  crossTerm T D v w 0 t z p + crossTerm T D v w h t (-z) p +
    (crossTerm T D v w 0 (t+h) (-z) p + crossTerm T D v w h (t+h) z p)

def quadratic (T : Hierarchy C) (D : WilsonData R C) (v : J → PositiveWord C)
    (c : J → ℂ) (h t : ℝ) (p : Option T.Character) :=
  ∑ i, ∑ j, entry T D (v i) (v j) h t (conj (c i) * c j) p

theorem readSum (D : WilsonData R C) {f : J → Option T.Character → ℝ} (hf : ∀ i, Reading T (f i)) :
    Reading T (fun p => ∑ i, f i p) := by
  classical
  suffices ∀ s : Finset J, Reading T (fun p => ∑ i ∈ s, f i p) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let w : PositiveWord C := ⟨⟨[],by simp⟩, by simp⟩
    have hz := termReading T D w (s := 0) (t := 0) le_rfl le_rfl 0
    unfold term at hz
    simpa using hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hf i) ih

theorem quadraticReading (v : J → PositiveWord C) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (quadratic T D v c h t) := by
  unfold quadratic
  apply readSum (D := D)
  intro i
  apply readSum (D := D)
  intro j
  exact .add (.add (crossReading T D _ _ le_rfl ht _) (crossReading T D _ _ hh ht _))
    (.add (crossReading T D _ _ le_rfl (add_nonneg ht hh) _)
      (crossReading T D _ _ hh (add_nonneg ht hh) _))

def shiftSharp (A : WightmanTheory H T.labels) (v : PositiveWord C) (s : ℝ) :=
  sharp A ((pointsOf T v).map (upBy s))

def inc (A : WightmanTheory H T.labels) (v : PositiveWord C) (h t : ℝ) :=
  shiftSharp A v t - shiftSharp A v (t+h)

def packetVector (A : WightmanTheory H T.labels) (v : J → PositiveWord C) (c : J → ℂ)
    (h t : ℝ) := ∑ i, c i • inc A (v i) h t

theorem crossGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v w : PositiveWord C} (hv : chronological v) (hw : chronological w)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ObservablePhases.read T (some x) (crossWord D v w s t) =
      inner ℂ (shiftSharp A v s) (shiftSharp A w t) := by
  have ha := upAbove (pointsAbove (T := T) hv) hs
  have hb := upAbove (pointsAbove (T := T) hw) ht
  have ho : ordered ((crossWord D v w s t).map (encode T)) := by
    rw [crossEncode S ad]; exact gramOrder ha hb
  rw [readValue S _ ho,crossEncode S ad,← sharpGram S ha hb]
  rfl

theorem entryGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v w : PositiveWord C} (hv : chronological v) (hw : chronological w)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (z : ℂ) :
    entry T D v w h t z (some x) = (z * inner ℂ (inc A v h 0) (inc A w h t)).re := by
  unfold entry crossTerm inc
  rw [crossGram S ad hv hw le_rfl ht,crossGram S ad hv hw hh ht,
      crossGram S ad hv hw le_rfl (add_nonneg ht hh),crossGram S ad hv hw hh (add_nonneg ht hh),
      zero_add,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [mul_sub,Complex.sub_re,neg_mul,Complex.neg_re]
  ring

theorem quadraticGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v : J → PositiveWord C} (hv : ∀ i, chronological (v i)) (c : J → ℂ)
    (hh : 0 ≤ h) (ht : 0 ≤ t) :
    quadratic T D v c h t (some x) =
      (inner ℂ (packetVector A v c h 0) (packetVector A v c h t)).re := by
  unfold packetVector
  rw [sum_inner]
  simp only [quadratic,inner_sum,inner_smul_left,inner_smul_right,
    Complex.re_sum,← mul_assoc,entryGram S ad (hv _) (hv _) hh ht]
  simp only [mul_comm (c _) (conj _)]
#print axioms quadraticGram
end SpectralTransfer

end

-- Packets.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J] {v : J → PositiveWord C}

theorem centeredInc (S : PhaseSource T x H A) {w : PositiveWord C}
    (hw : chronological w) (hh : 0 ≤ h) :
    inner ℂ A.fields.vacuum.1 (inc A w h 0) = 0 := by
  have nil : above (T := T) [] := by simp [above,ordered]
  have eq : A.fields.vacuum.1 = sharp A [] :=
      by simpa [regular,FieldSystem.vector] using sharpLimit S nil
  have u := pointsAbove (T := T) hw
  have e (s : ℝ) (hs : 0 ≤ s) :
      inner ℂ A.fields.vacuum.1 (shiftSharp A w s) = value S (pointsOf T w) := by
    rw [eq,shiftSharp,sharpGram S nil (upAbove u hs)]
    simpa [gramList] using gramShift S nil u s
  rw [inc,zero_add,inner_sub_right,e 0 le_rfl,e h hh,sub_self]

theorem centeredPacket (S : PhaseSource T x H A)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) :
    inner ℂ A.fields.vacuum.1 (packetVector A v c h 0) = 0 := by
  rw [packetVector,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,centeredInc S (hv i) hh,mul_zero]

def packetWalk (S : PhaseSource T x H A) (hv : ∀ i, chronological (v i)) (c : J → ℂ)
    (hh : 0 ≤ h) : Orbit A (packetVector A v c h 0) where
  U := zone (Finset.univ.toList.flatMap (fun i => pointsOf T (v i)))
  connected := zoneConnected _
  contains t ht a ha := by
    obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
    simpa using lt_of_le_of_lt (neg_nonpos.mpr ht) ((pointsAbove (T := T) (hv i)).2 a ha)
  V z := ∑ i, c i • ((walk S (pointsAbove (hv i))).V z -
    (walk S (upAbove (pointsAbove (hv i)) hh)).V z)
  analytic w := by
    simp only [inner_sum,inner_smul_right,inner_sub_right]
    apply Finset.analyticOnNhd_fun_sum
    intro i _ z hz
    have mem : z ∈ zone (pointsOf T (v i)) := fun a ha =>
      hz a (List.mem_flatMap.mpr ⟨i,by simp,ha⟩)
    have more : z ∈ zone ((pointsOf T (v i)).map (upBy h)) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact lt_of_lt_of_le (mem b hb) (le_add_of_nonneg_right hh)
    exact analyticAt_const.mul (((walk S (pointsAbove (hv i))).analytic w z mem).sub
      ((walk S (upAbove (pointsAbove (hv i)) hh)).analytic w z more))
  realTime r := by
    have ez : upBy (T := T) 0 = id := by funext a; simp [upBy]
    simp only [Orbit.realTime,packetVector,map_sum,map_smul,inc,shiftSharp,ez,List.map_id,
      zero_add,map_sub]

theorem packetWalkValue (S : PhaseSource T x H A) (hv : ∀ i, chronological (v i))
    (c : J → ℂ) (hh : 0 ≤ h) (t : ℝ) :
    (packetWalk S hv c hh).V (-t:ℝ) = packetVector A v c h t := by
  have add : upBy (T := T) t ∘ upBy h = upBy (t+h) := by
    funext a; simp [upBy,add_assoc,add_comm h t]
  simp only [packetWalk,walkValue,List.map_map,add,packetVector,inc,shiftSharp]

theorem packetLaplace (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    quadratic T D v c h t (some x) =
      ∫ p, Real.exp (-t*time p) ∂A.energyMomentum.diagonal (packetVector A v c h 0) := by
  rw [quadraticGram S ad hv c hh ht,← packetWalkValue S hv c hh t,
      orbitLaplace S.axioms.w0 _ ht]
  apply integral_congr_ae
  filter_upwards [positiveSupport S.axioms.w0 _ (centeredPacket S hv c hh)] with p hp
  simp [heat,max_eq_left hp.le]

theorem packetZero (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) :
    quadratic T D v c h 0 (some x) = ‖packetVector A v c h 0‖^2 := by
  rw [quadraticGram S ad hv c hh le_rfl]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _
#print axioms packetLaplace
#print axioms centeredPacket
end SpectralTransfer

end

-- GridSites.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases Filter Topology
open scoped ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t δ : ℝ}
    {U : Set Spacetime} {K : Set C.Token} {J : Type} [Fintype J]

theorem shiftRational {x : Spacetime} (hx : x ∈ rationalSites) (s : ℚ) :
    advance s x ∈ rationalSites := by
  obtain ⟨q,rfl⟩ := hx
  refine ⟨fun i => q i + if i = timeAxis then s else 0,?_⟩
  ext i
  by_cases hi : i = timeAxis <;> simp [advance,hi]

theorem advanceWindow (u : Samples a b U rationalSites K) :
    ∃ d : ℚ, 0 < (d:ℝ) ∧ ∀ s : ℚ, 0 ≤ (s:ℝ) → (s:ℝ) ≤ (d:ℝ) →
      ∃ w : Samples a b U rationalSites K, ∀ ha : 0 ≤ a, (w.word ha).w.val = later s (u.word ha) := by
  have he : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ i, time (u.sites i) + z < b := by
    rw [eventually_all]
    intro i
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (u.property.times i).2)).filter_mono nhdsWithin_le_nhds] with z hz
    exact (lt_sub_iff_add_lt'.mp hz)
  obtain ⟨e,he,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨d,hd,hde⟩ := exists_rat_btwn (show 0 < e from he)
  refine ⟨d,hd,fun s hs hs' => ?_⟩
  let q := fun i => advance s (u.sites i)
  have eq (i) : time (q i) = time (u.sites i) + s := by simp [q,advance,time]
  have hf : Fits a b U q := by
    constructor
    · intro i
      rw [eq]
      exact ⟨lt_of_lt_of_le (u.property.times i).1 (le_add_of_nonneg_right hs),
        lt_of_le_of_lt (add_le_add_right hs' _) (sub (show (d:ℝ) ∈ Set.Ioo 0 e from ⟨hd,hde⟩) i)⟩
    · intro i
      have key : eraseTime (q i) = eraseTime (u.sites i) := by
        ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,q,advance,hj]
      rw [key]; exact u.property.space i
    intro i j hij
    simp only [eq]
    exact add_lt_add_left (u.property.mono hij) _
  let w : Samples a b U rationalSites K :=
    ⟨⟨u.val.1,fun i => (⟨q i,shiftRational (u.val.2 i).1.property s⟩,(u.val.2 i).2)⟩,hf⟩
  refine ⟨w,fun ha => ?_⟩
  unfold later Samples.word
  rw [List.map_ofFn]
  rfl

theorem laterCompose {u v : PositiveWord C} {s : ℝ} (eq : v.w.val = later s u) (t : ℝ) :
    later t v = later (t+s) u := by
  unfold later
  rw [eq,later,List.map_map]
  apply List.map_congr_left
  intro p _
  change (advance t (advance s p.1),p.2) = _
  have e : advance t (advance s p.1) = advance (t+s) p.1 := by
    ext i
    by_cases hi : i = timeAxis <;> simp [advance,hi,add_assoc,add_comm s t]
  rw [e]

theorem entryShift {u v w : PositiveWord C} {s r : ℝ}
    (e : v.w.val = later s u) (f : w.w.val = later r u)
    (z : ℝ) (h t : ℝ) :
    entry T D v w h t (z:ℂ) none = z * crossed T D u h s (t+r) := by
  unfold entry crossTerm crossWord crossed term pairWord
  simp only [laterCompose e,laterCompose f,zero_add,add_comm h s,
    show t+h+r = t+r+h by ring,neg_mul,one_mul,Complex.neg_re,Complex.re_ofReal_mul]
  ring

def TableBound (T : Hierarchy C) (D : WilsonData R C) {ι : Type}
    (A : ι → PositiveWord C) (h t B : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (u : J → ι) (c : J → ℂ),
    quadratic T D (A ∘ u) c h t none ≤ B * quadratic T D (A ∘ u) c h 0 none

theorem tableLocal {ha : 0 ≤ a}
    (bound : TableBound T D (catalogue ha b U rationalSites K) h t (Real.exp (-δ*t))) :
    LocalBound T D (catalogue ha b U rationalSites K) h t δ := by
  intro u
  obtain ⟨d,hd,shift⟩ := advanceWindow u
  refine ⟨d,hd,?_⟩
  intro k J inst c s hs
  let q : J → ℚ := fun j => s j * (d/2^k)
  have cast (j) : (q j:ℝ) = (s j:ℝ) * (d/2^k) := by simp [q]
  have hp (j) : 0 ≤ (q j:ℝ) := by rw [cast]; positivity
  have ub (j) : (q j:ℝ) ≤ d := by
    rw [cast]
    calc
      _ ≤ (2:ℝ)^k * (d/2^k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  choose w ew using fun j => shift (q j) (hp j) (ub j)
  have eq (z : ℝ) :
      quadratic T D (catalogue ha b U rationalSites K ∘ w) (fun i => (c i:ℂ)) h z none =
        localForm T D (u.word ha) h c (fun j => (s j:ℝ)*(d/2^k)) z := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [catalogue,Function.comp_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
      entryShift (ew i ha) (ew j ha),cast]
  have result := bound J w (fun i => (c i:ℂ))
  rw [eq,eq] at result
  exact result
#print axioms tableLocal
end SpectralTransfer

end

-- Compare.lean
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

end

-- TraceVector.lean
noncomputable section


open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}

def selectedSource (P : Phases T) : PhaseSource T T.selected T.H T.theory := by
  let F (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) := PhaseSource T T.selected Z.1 Z.2
  change F ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact P.source _

def traceLetter (T : Hierarchy C) (r : ℝ) : Letter T :=
  ⟨T.toLabel 4 T.centeredTrace,0,r/2⟩

theorem traceGram (S : PhaseSource T T.selected T.H T.theory) {r : ℝ} (hr : 0 < r) :
    T.traceTwo r =
      inner ℂ (sharp T.theory [traceLetter T r]) (sharp T.theory [traceLetter T r]) := by
  let a := traceLetter T r
  have ha : above [a] := by simp [above,ordered,a,traceLetter,hr]
  have left : time (Hierarchy.timePair r 0) = -(r/2) := by
    rfl
  have right : time (Hierarchy.timePair r 1) = r/2 := by
    rfl
  have mono : StrictMono (fun i => time (Hierarchy.timePair r i)) := by
    intro i j hij
    have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    simp only [ei,ej,left,right]
    linarith
  let w := [turn T.theory a,a]
  have h1 : Hierarchy.imaginaryTimes (Hierarchy.timePair r) = fun i : Fin 2 => stamp (w.get i) := by
    funext i
    change (time (Hierarchy.timePair r i) : ℂ)*Complex.I = _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [left]; simp [w,stamp,turn,a,traceLetter,time,mul_comm]
    · rw [right]; simp [w,stamp,a,traceLetter,time,mul_comm]
  have h2 : Hierarchy.spatialPoints (Hierarchy.timePair r) =
      fun i : Fin 2 => spatial (w.get i).y := by
    funext i
    ext j
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp [Hierarchy.spatialPoints,Hierarchy.timePair,w,turn,a,traceLetter,spatial]
  have h3 : (fun _ : Fin 2 => T.toLabel 4 T.centeredTrace) = fun i : Fin 2 => (w.get i).l := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [w,turn,a,traceLetter,S.centeredAdjoint]
  have e := S.euclidean 2 (fun _ => ⟨4,T.centeredTrace⟩) _ mono
  rw [sharpGram S ha ha]
  change T.traceTwo r = value S w
  have f := sampleValue S w id
  rw [List.map_id] at f
  rw [← f]
  change S.wave 2 _ _ (fun _ => T.toLabel 4 T.centeredTrace) = T.traceTwo r at e
  rw [h1,h2,h3] at e
  exact e.symm

theorem traceNonzero (P : Phases T) (tr : T.TraceTest) :
    ∃ v : T.H.carrier, inner ℂ T.theory.fields.vacuum.1 v = 0 ∧ v ≠ 0 := by
  let S := selectedSource P
  have existsR : ∃ r, 0 < r ∧ T.traceTwo r ≠ 0 := by
    by_contra! e
    apply tr.excludes []
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [Hierarchy.wickProfile] using e r hr
  obtain ⟨r,hr,ne⟩ := existsR
  have ha : above [traceLetter T r] := by simp [above,ordered,traceLetter,hr]
  refine ⟨sharp T.theory [traceLetter T r],?_,?_⟩
  · have lim := (tendsto_const_nhds (x := T.theory.fields.vacuum.1)).inner
      (𝕜 := ℂ) (sharpLimit S ha)
    refine tendsto_nhds_unique lim ?_
    exact (tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall fun n =>
      (tr.centered (site (scaleN n) 0 (r/2) Complex.I)).symm)
  intro eq
  apply ne
  rw [traceGram S hr,eq,inner_zero_left]
#print axioms traceNonzero
end SpectralTransfer

end

-- Quotients.lean
noncomputable section


open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t B : ℝ}
    {U : Set Spacetime} {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {P : Phases T} {ι : Type} {A : ι → PositiveWord C}

def mixedRatios (T : Hierarchy C) (D : WilsonData R C) {ι : Type}
    (A : ι → PositiveWord C) (h t : ℝ) : Set ℝ :=
  {z | ∃ (J : Type) (_ : Fintype J) (u : J → ι) (c : J → ℂ),
    0 < quadratic T D (A ∘ u) c h 0 none ∧ z =
      quadratic T D (A ∘ u) c h t none / quadratic T D (A ∘ u) c h 0 none}

theorem ratioUpper (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (A i)) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    B ∈ upperBounds (mixedRatios T D A h t) ↔ TableBound T D A h t B := by
  constructor
  · intro bound J inst u c
    by_cases pos : 0 < quadratic T D (A ∘ u) c h 0 none
    · exact (div_le_iff₀ pos).mp (bound ⟨J,inst,u,c,pos,rfl⟩)
    have ez := le_antisymm (le_of_not_gt pos)
      (tableNonneg r P ad (v := A ∘ u) (fun i => hv (u i)) c hh le_rfl)
    have he := tableContract r P ad hv hh ht J u c
    rw [ez,mul_zero] at he ⊢
    exact he
  · rintro bound _ ⟨J,inst,u,c,pos,rfl⟩
    exact (div_le_iff₀ pos).mpr (bound J u c)

theorem energyPositive (w0 : Q.W0) {v : H.carrier} (hv : v ≠ 0) (ht : 0 ≤ t) :
    0 < energyForm Q v t := by
  have hn : NeZero (Q.energyMomentum.diagonal v) := by
    constructor
    intro e
    have k := massDiag Q.energyMomentum v
    rw [e] at k
    simp at k
    exact (pow_pos (norm_pos_iff.mpr hv) 2).ne k
  rw [energyHeat w0]
  exact integral_exp_pos (f := fun p => -t * max (time p) 0) (heatInt _ ht)

theorem selectedBound (bd : EveryBound P t B) : PhaseBound T.theory t B := by
  let prop (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) := PhaseBound Z.2 t B
  change prop ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact bd T.selected

theorem compareUpper (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 < t)
    (bound : B ∈ upperBounds (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t))
    (hB : 0 ≤ B) : EveryBound P t B := by
  have bd := (ratioUpper r P ad (fun u => u.ordered ha) hh.le ht.le).mp bound
  intro x v hv
  apply le_of_forall_pos_le_add
  intro ε he
  by_cases vn : v = 0
  · simpa [vn] using (energyContract (P.source x).axioms.w0 v ht.le).trans
      (show ‖v‖^2 ≤ B*‖v‖^2+ε by simp [vn,he.le])
  have hn : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr vn) _
  let B' := B + ε / ‖v‖^2
  have lb : B < B' := lt_add_of_pos_right _ (div_pos he hn)
  have larger : TableBound T D (catalogue ha b U rationalSites (basisTokens r)) h t B' := by
    intro J inst u c
    apply (bd J u c).trans
    refine mul_le_mul_of_nonneg_right lb.le ?_
    exact tableNonneg r P ad (fun i => (u i).ordered ha) c hh.le le_rfl
  have result := tableToPhase r P ad ha hb op hp zero hh ht (hB.trans_lt lb) larger x v hv
  rwa [show B' * ‖v‖^2 = B*‖v‖^2+ε by unfold B'; rw [add_mul,div_mul_cancel₀ _ hn.ne']] at result

theorem ratiosExist (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T) (tr : T.TraceTest)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (t : ℝ) :
    (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t).Nonempty := by
  by_contra fail
  have empty : (0:ℝ) ∈ upperBounds
      (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h 1) := by
    rintro _ ⟨J,inst,u,c,pos,rfl⟩
    exact (fail ⟨_,J,inst,u,c,pos,rfl⟩).elim
  have all := compareUpper r P ad ha hb op hp zero hh zero_lt_one empty le_rfl
  obtain ⟨v,hv,vn⟩ := traceNonzero P tr
  have bad := selectedBound all v hv
  rw [zero_mul] at bad
  exact (energyPositive (selectedSource P).axioms.w0 vn zero_le_one).not_ge bad
#print axioms ratiosExist
end SpectralTransfer

end

-- Layers.lean
noncomputable section



open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 170000
variable {H : HilbertSpace} {t s : ℝ}

def level (t : ℝ) (n i : ℕ) : Set Spacetime :=
  {p | (i:ℝ) < ((n:ℝ)+1) * heat t p}

theorem levelMeas (t : ℝ) (n i : ℕ) : MeasurableSet (level t n i) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuousHeat t))).measurableSet

def stair (t : ℝ) (n : ℕ) (p : Spacetime) : ℝ :=
  (scaleN n).val * ∑ i ∈ Finset.range (n+1), (level t n i).indicator (fun _ => (1:ℝ)) p

theorem stairRange (ht : 0 ≤ t) (n : ℕ) (p : Spacetime) :
    heat t p ≤ stair t n p ∧ stair t n p ≤ heat t p + (scaleN n).val := by
  let x := ((n:ℝ)+1) * heat t p
  have hx : 0 ≤ x := mul_nonneg (by positivity) (heatRange ht p).1
  have hn : ⌈x⌉₊ ≤ n+1 := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_of_le_one_right (by positivity) (heatRange ht p).2)
  have eq : (Finset.range (n+1)).filter (fun i : ℕ => (i:ℝ) < x) = Finset.range ⌈x⌉₊ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,← Nat.lt_ceil]
    exact ⟨And.right,fun h => ⟨h.trans_le hn,h⟩⟩
  have sum : stair t n p = (⌈x⌉₊:ℝ) / (n+1:ℝ) := by
    unfold stair
    simp only [Set.indicator,level,Set.mem_setOf_eq]
    change _ * (∑ i ∈ Finset.range (n+1), if (i:ℝ) < x then (1:ℝ) else 0) = _
    rw [← Finset.sum_filter,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    simp [scaleN,div_eq_mul_inv,mul_comm]
  have hn' : 0 < (n:ℝ)+1 := by positivity
  rw [sum]
  constructor
  · rw [le_div_iff₀ hn',mul_comm]
    exact Nat.le_ceil x
  · change _ ≤ heat t p + 1 / ((n:ℝ)+1)
    rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm]
    exact (Nat.ceil_lt_add_one hx).le

theorem stairIntegral {μ : Measure Spacetime} {f : Spacetime → ℝ}
    (hf : Integrable f μ) (t : ℝ) (n : ℕ) :
    Integrable (fun p => stair t n p * f p) μ ∧
    (∫ p, stair t n p * f p ∂μ) =
      (scaleN n).val * ∑ i ∈ Finset.range (n+1), ∫ p in level t n i, f p ∂μ := by
  have e : (fun p => stair t n p * f p) =
      fun p => (scaleN n).val * ∑ i ∈ Finset.range (n+1), (level t n i).indicator f p := by
    funext p
    rw [stair,mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p ∈ level t n i <;> simp [h]
  rw [e]
  have hi (i : ℕ) (_ : i ∈ Finset.range (n+1)) := hf.indicator (levelMeas t n i)
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp only [integral_indicator (levelMeas t n _)]

theorem stairError {μ : Measure Spacetime} [IsFiniteMeasure μ] {f : Spacetime → ℝ}
    (hf : Integrable f μ) (hf' : ∀ p, 0 ≤ f p) (ht : 0 ≤ t) (n : ℕ)
    (hi : Integrable (fun p => heat t p * f p) μ) :
    |(∫ p, stair t n p * f p ∂μ) - ∫ p, heat t p * f p ∂μ| ≤
      (scaleN n).val * ∫ p, f p ∂μ := by
  have hs := (stairIntegral hf t n).1
  rw [← integral_sub hs hi,← integral_const_mul]
  have nonneg (p) : 0 ≤ stair t n p * f p - heat t p * f p :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (stairRange ht n p).1 (hf' p))
  rw [abs_of_nonneg (integral_nonneg nonneg)]
  apply integral_mono (hs.sub hi) (hf.const_mul _)
  intro p
  simp only [Pi.sub_apply,← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [(stairRange ht n p).2]) (hf' p)

def layerOp (E : EnergyMomentumMeasure H) (t : ℝ) (n : ℕ) : H.Operator :=
  ((scaleN n).val:ℂ) • ∑ i ∈ Finset.range (n+1), E.projection (level t n i)

theorem layerPair (E : EnergyMomentumMeasure H) (v w : H.carrier) {f : Spacetime → ℝ}
    (hf : Integrable f (E.diagonal v)) (t : ℝ) (n : ℕ)
    (pair : ∀ B, MeasurableSet B → inner ℂ v (E.projection B w) =
      ((∫ p in B, f p ∂E.diagonal v : ℝ):ℂ)) :
    inner ℂ v (layerOp E t n w) = ((∫ p, stair t n p * f p ∂E.diagonal v : ℝ):ℂ) := by
  rw [(stairIntegral hf t n).2]
  simp only [layerOp,smul_apply,sum_apply,
    inner_smul_right,inner_sum,pair _ (levelMeas _ _ _),Complex.ofReal_mul,Complex.ofReal_sum]

theorem layerDiag (E : EnergyMomentumMeasure H) (v : H.carrier) (t : ℝ) (n : ℕ) :
    inner ℂ v (layerOp E t n v) = ((∫ p, stair t n p ∂E.diagonal v : ℝ):ℂ) := by
  simpa using layerPair E v v (integrable_const (1:ℝ)) t n (fun B hb => by
    rw [← E.diagonalIdentity hb]
    simp)

#print axioms layerDiag
end SpectralTransfer

end

-- HeatOp.lean
noncomputable section


open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {H : HilbertSpace} {t s : ℝ}

theorem normByForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (L : V →L[ℂ] V) (f : V → ℝ) (form : ∀ v, inner ℂ v (L v) = (f v:ℂ))
    {B : ℝ} (hB : 0 ≤ B) (bd : ∀ v, |f v| ≤ B * ‖v‖^2) : ‖L‖ ≤ B := by
  have eq (v : V) : inner ℂ (L v) v = (f v:ℂ) := by rw [← inner_conj_symm,form,Complex.conj_ofReal]
  have symm : L.toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    change conj (inner ℂ (L v) v) = inner ℂ (L v) v
    rw [eq,Complex.conj_ofReal]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient L symm]
  apply ciSup_le
  intro v
  by_cases e : v = 0
  · simpa [e] using hB
  change |(inner ℂ (L v) v).re / ‖v‖^2| ≤ B
  rw [eq,Complex.ofReal_re,abs_div,abs_sq,div_le_iff₀ (pow_pos (norm_pos_iff.mpr e) _)]
  exact bd v

theorem layerError (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t) (n : ℕ) :
    |(∫ p, stair t n p ∂E.diagonal v) - ∫ p, heat t p ∂E.diagonal v| ≤
      (scaleN n).val * ‖v‖^2 := by
  simpa [massDiag] using stairError (μ := E.diagonal v) (integrable_const (1:ℝ))
    (fun _ => zero_le_one) ht n (by simpa using heatInt (E.diagonal v) ht)

theorem layerCauchy (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) : CauchySeq (layerOp E t) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scaleLimit.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have pos (k : ℕ) : 0 < (scaleN k).val := by simp [scaleN]; positivity
  have hmn : (scaleN m).val + (scaleN n).val < ε := by
    simpa using add_lt_add (hN m hm) (hN n hn)
  refine lt_of_le_of_lt ?_ hmn
  let F (n : ℕ) (v : H.carrier) := ∫ p, stair t n p ∂E.diagonal v
  apply normByForm _ (fun v => F m v - F n v) _ (add_nonneg (pos m).le (pos n).le)
  · intro v
    rw [add_mul]
    exact (abs_sub_le _ (∫ p, heat t p ∂E.diagonal v) _).trans
      (add_le_add (layerError E v ht m) (by rw [abs_sub_comm]; exact layerError E v ht n))
  intro v
  rw [sub_apply,inner_sub_right,layerDiag,layerDiag,Complex.ofReal_sub]

def heatOp (E : EnergyMomentumMeasure H) (t : ℝ) : H.Operator :=
  limUnder atTop (layerOp E t)

theorem heatOpLimit (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) :
    Tendsto (layerOp E t) atTop (𝓝 (heatOp E t)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (layerCauchy E ht))

theorem heatPair (E : EnergyMomentumMeasure H) (v w : H.carrier)
    {f : Spacetime → ℝ} (hf : Integrable f (E.diagonal v)) (hp : ∀ p, 0 ≤ f p) (ht : 0 ≤ t)
    (hi : Integrable (fun p => heat t p * f p) (E.diagonal v))
    (pair : ∀ B, MeasurableSet B → inner ℂ v (E.projection B w) =
      ((∫ p in B, f p ∂E.diagonal v : ℝ):ℂ)) :
    inner ℂ v (heatOp E t w) = ((∫ p, heat t p * f p ∂E.diagonal v : ℝ):ℂ) := by
  have hl : Tendsto (fun n => ∫ p, stair t n p * f p ∂E.diagonal v) atTop
      (𝓝 (∫ p, heat t p * f p ∂E.diagonal v)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    have h := scaleLimit.mul_const (∫ p, f p ∂E.diagonal v)
    rw [zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (stairError hf hp ht n hi) hn
  have g := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ)
    (((show Continuous (fun L : H.Operator => L w) from continuous_id.clm_apply continuous_const).tendsto _).comp (heatOpLimit E ht))
  exact tendsto_nhds_unique g ((Complex.continuous_ofReal.tendsto _ |>.comp hl).congr'
    (Eventually.of_forall fun n => (layerPair E v w hf t n pair).symm))

theorem heatDiag (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t) :
    inner ℂ v (heatOp E t v) = ((∫ p, heat t p ∂E.diagonal v : ℝ):ℂ) := by
  simpa using heatPair E v v (integrable_const (1:ℝ)) (fun _ => zero_le_one) ht
    (by simpa using heatInt (E.diagonal v) ht) (fun B hb => by rw [← E.diagonalIdentity hb]; simp)

#print axioms heatOpLimit
#print axioms heatDiag
end SpectralTransfer

end

-- Semigroup.lean
noncomputable section


open MeasureTheory YangMills Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {H : HilbertSpace} {t s : ℝ} {Λ : FieldLabels} {Q : WightmanTheory H Λ}

theorem heatSymm (E : EnergyMomentumMeasure H) (ht : 0 ≤ t) (v w : H.carrier) :
    inner ℂ (heatOp E t v) w = inner ℂ v (heatOp E t w) := by
  have h : (heatOp E t).toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    change conj (inner ℂ (heatOp E t v) v) = inner ℂ (heatOp E t v) v
    rw [← inner_conj_symm (heatOp E t v) v,heatDiag _ _ ht,Complex.conj_ofReal,Complex.conj_ofReal]
  exact h v w

theorem operatorExt {L K : H.Operator}
    (eq : ∀ v, inner ℂ v (L v) = inner ℂ v (K v)) : L = K := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro v
  change inner ℂ (L v) v = inner ℂ (K v) v
  rw [← inner_conj_symm (L v) v,← inner_conj_symm (K v) v,eq]

theorem heatIdentity (E : EnergyMomentumMeasure H) :
    heatOp E 0 = ContinuousLinearMap.id ℂ H.carrier := by
  apply operatorExt (H := H)
  intro v
  rw [heatDiag _ _ le_rfl,ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K]
  simp [heat,massDiag]

theorem heatCut (E : EnergyMomentumMeasure H) (v : H.carrier) (ht : 0 ≤ t)
    (B : Set Spacetime) (hb : MeasurableSet B) :
    inner ℂ v (E.projection B (heatOp E t v)) =
      ((∫ p in B, heat t p ∂E.diagonal v : ℝ):ℂ) := by
  let f := B.indicator (fun _ => (1:ℝ))
  have pos (p) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have e : (fun p => heat t p * f p) = B.indicator (heat t) := by
    funext p; by_cases hp : p ∈ B <;> simp [hp,f]
  have h := heatPair E v (E.projection B v) ((integrable_const (1:ℝ)).indicator hb) pos ht
    (by rw [e]; exact (heatInt _ ht).indicator hb) (fun D hd => by
      rw [← ContinuousLinearMap.comp_apply,E.intersection hd hb,← E.diagonalIdentity (hd.inter hb),
        integral_indicator hb,integral_const,Measure.real,Measure.real,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,Measure.restrict_apply hb,Set.inter_comm]
      simp)
  rw [e,integral_indicator hb,← heatSymm _ ht] at h
  have ad := ContinuousLinearMap.adjoint_inner_left (E.projection B) (heatOp E t v) v
  rw [E.selfAdjoint hb] at ad
  rw [← ad,← inner_conj_symm,h,Complex.conj_ofReal]

theorem heatSemigroup (E : EnergyMomentumMeasure H) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (heatOp E s).comp (heatOp E t) = heatOp E (s+t) := by
  apply operatorExt (H := H)
  intro v
  have ht' := heatInt (E.diagonal v) (add_nonneg hs ht)
  simp only [show heat (s+t) = fun p => heat s p * heat t p from funext (heatAdd s t)] at ht'
  rw [ContinuousLinearMap.comp_apply,heatDiag _ _ (add_nonneg hs ht),
    heatPair E v _ (heatInt _ ht) (fun p => (heatRange ht p).1) hs ht' (heatCut E v ht)]
  simp only [heatAdd]

theorem heatVacuum (ax : Q.Axioms) (ht : 0 ≤ t) :
    heatOp Q.energyMomentum t Q.fields.vacuum.1 = Q.fields.vacuum.1 := by
  let v := Q.fields.vacuum.1
  let E := Q.energyMomentum
  let o : Orbit Q v :=
    { U := Set.univ
      connected := isPreconnected_univ
      contains := fun _ _ => Set.mem_univ _
      V := fun _ => v
      analytic := fun _ _ _ => analyticAt_const
      realTime := fun a => by rw [← Q.translationCompatibility]; exact (ax.w2.vacuumInvariant _).symm }
  have form (s) (hs : 0 ≤ s) : RCLike.re (inner ℂ v (heatOp E s v)) = ‖v‖^2 := by
    rw [heatDiag _ _ hs]
    exact (orbitLaplace ax.w0 o hs).symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have norm : ‖heatOp E t v‖^2 = ‖v‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),heatSymm _ ht,← ContinuousLinearMap.comp_apply,
      heatSemigroup E ht ht,form _ (add_nonneg ht ht)]
  have z : ‖v - heatOp E t v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm,form _ ht]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm

#print axioms heatIdentity
#print axioms heatSemigroup
#print axioms heatVacuum
end SpectralTransfer

end

-- Restricted.lean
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

end

-- Optimum.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction
namespace SpectralTransfer
set_option maxHeartbeats 180000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t B : ℝ}
    {U : Set Spacetime} {P : Phases T} {ι : Type} {A : ι → PositiveWord C}

theorem optimum (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T) (tr : T.TraceTest)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 ≤ t) :
    IsLUB (mixedRatios T D (catalogue ha b U rationalSites (basisTokens r)) h t)
      (⨆ x, sectorNorm P ht x) := by
  let A := catalogue ha b U rationalSites (basisTokens r)
  have hv : ∀ i, chronological (A i) := fun i => i.ordered ha
  constructor
  · exact (ratioUpper r P ad hv hh.le ht).mpr (phaseToTable r ad hv hh.le ht (supUpper P ht))
  intro B bd
  obtain ⟨z,mem⟩ := ratiosExist r P ad tr ha hb op hp zero hh t
  have le := bd mem
  obtain ⟨J,inst,u,c,pos,rfl⟩ := mem
  have nonneg : 0 ≤ B := (div_nonneg (tableNonneg r P ad
    (v := A ∘ u) (fun i => hv (u i)) c hh.le ht) pos.le).trans le
  apply (phaseSup P ht).2
  rintro _ ⟨x,rfl⟩
  apply restrictedNorm _ ht nonneg
  rcases ht.eq_or_lt with e|ht'
  · subst t
    have big : 1 ≤ B := by rwa [div_self pos.ne'] at le
    intro v _
    rw [energyZero]
    exact le_mul_of_one_le_left (sq_nonneg _) big
  exact compareUpper r P ad ha hb op hp zero hh ht' bd nonneg x

theorem continuumOptimum {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (P : Phases T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) (ht : 0 ≤ t) :
    sSup (mixedRatios T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h t)
      = (⨆ x, sectorNorm P ht x) ∧
    ‖restrictedHeat (selectedSource P).axioms ht‖ ≤
      sSup (mixedRatios T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h t) := by
  have ex := ratiosExist c.reconstruction P c.adjoints c.trace ha hb op hp zero hh t
  have lub := optimum c.reconstruction P c.adjoints c.trace ha hb op hp zero hh ht
  rw [lub.csSup_eq ex]
  exact ⟨rfl,supSelected P ht⟩
#print axioms optimum
#print axioms continuumOptimum
end SpectralTransfer

end

-- Individual.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}

/-- A single uniform-in-time constant, evaluated at the unshifted word.
    Both the phase and the mixed claims include positivity. -/
theorem individualRate {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) {v : PositiveWord C} (hv : chronological v)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (x : Option T.Character) :
    0 ≤ difference T D v h t x ∧
    (1+t)^2 * difference T D v h t x ≤ (1+2*h)^2 * term T D v 0 0 1 x := by
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (fun _ : Unit => v) (fun _ => hv)
  cases x with
  | none =>
    exact ⟨(mixedContract c.reconstruction L hh () ht).1,mixedRate c.reconstruction L hh ht ()⟩
  | some x =>
    refine ⟨?_,phaseRate L hh ht () x⟩
    rw [laplaceDifference L hh () x ht]
    exact MeasureTheory.integral_nonneg fun p => mul_nonneg (heatRange ht p).1 (sq_nonneg _)
#print axioms individualRate
end SpectralTransfer

end

-- Agreement.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x y : T.Character} {H I : HilbertSpace} {A : WightmanTheory H T.labels}
    {B : WightmanTheory I T.labels} {u : H.carrier} {z : I.carrier}
    {v w : List (Letter T)} {a b : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C} {n : ℕ} {h : Fin n → ℝ}


def agrees (A : WightmanTheory H T.labels) (B : WightmanTheory I T.labels)
    (u : H.carrier) (z : I.carrier) (v : List (Letter T)) :=
  inner ℂ u (sharp A v) = inner ℂ z (sharp B v)

theorem subSmall {f g : ℝ → ℂ} (hf : SmallJumps f) (hg : SmallJumps g) :
    SmallJumps (fun t => f t - g t) := by
  obtain ⟨r,C,hr,hc,le⟩ := hf
  obtain ⟨s,D,hs,hd,le'⟩ := hg
  refine ⟨min r s,C+D,lt_min hr hs,add_nonneg hc hd,?_⟩
  intro m hm d lim x
  have e (k : ℕ) (y) : jump d (fun t => f t - g t) k y = jump d f k y - jump d g k y := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [jumpSucc,ih,ih,jumpSucc,jumpSucc]; abel
  rw [e,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (le m hm d (le_min_iff.mp lim).1 x)
    (le' m hm d (le_min_iff.mp lim).2 x))

theorem moveAgreement (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T) {q : Letter T}
    (hv : above (v ++ q::w)) (d : Spacetime)
    (hl : ∀ᶠ t : ℝ in 𝓝 0, agrees A B u z (v ++ (q::w).map (move (t • d)))) :
    agrees A B u z (v ++ (q::w).map (move d)) := by
  have h := subSmall (movingSmall S (turnTwice S r ad) hv d (innerSL ℂ u))
    (movingSmall Z (turnTwice Z r ad) hv d (innerSL ℂ z))
  have e := propagate h (hl.mono (fun _ e => sub_eq_zero.mpr e)) 1
  simpa [agrees] using sub_eq_zero.mp e

theorem agreeLabels (S : PhaseSource T x H A) (Z : PhaseSource T y I B) {L : Set T.labels.carrier}
    (sp : Submodule.span ℂ L = ⊤)
    (init : ∀ p, admissible a b U p → inLab L p → agrees A B u z p)
    (hv : inLab L v) (h : admissible a b U (v ++ w)) :
    agrees A B u z (v ++ w) := by
  induction w generalizing v with
  | nil => exact init _ h (by simpa using hv)
  | cons q w ih =>
    let F := fun n => (innerSL ℂ u).toLinearMap.comp (inSlot A v w q (scaleN n)) -
      (innerSL ℂ z).toLinearMap.comp (inSlot B v w q (scaleN n))
    have eq (l) : agrees A B u z (v ++ relabel q l::w) ↔
        Tendsto (fun n => F n l) atTop (𝓝 0) := by
      have hv := (changeSlot h l).1
      have lim := ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (sharpLimit S hv)).sub
        ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) (sharpLimit Z hv))
      exact ⟨fun e => by rw [sub_eq_zero.mpr e] at lim; exact lim,
        fun e => sub_eq_zero.mp (tendsto_nhds_unique lim e)⟩
    apply (eq q.l).mpr
    have hm : q.l ∈ Submodule.span ℂ L := by rw [sp]; trivial
    generalize q.l = l at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      apply (eq y).mp
      have e : v ++ relabel q y::w = (v ++ [relabel q y]) ++ w := by simp
      have a' := changeSlot h y
      rw [e] at a' ⊢
      apply ih _ a'
      rw [inLab,List.forall_mem_append]
      exact ⟨hv,by simp [relabel,hy]⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add,add_zero] using hy.add hz
    | smul c y _ hy => simpa only [map_smul,smul_zero] using hy.const_smul c

theorem agreeSites (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (ha : 0 ≤ a) (op : IsOpen U)
    (dense : Dense Y)
    (tested : ∀ w : Samples a b U Y K, agrees A B u z (pointsOf T (w.word ha)))
    (k : Fin n → K) {p : Fin n → Spacetime} (hp : Fits a b U p) :
    agrees A B u z (atSites T (fun i => WilsonData.physicalLabel T (k i).val) p) := by
  choose q hq hlim using fun i => mem_closure_iff_seq_limit.mp (dense (p i))
  let w := fun j i => q i j
  have he : Tendsto w atTop (𝓝 p) := tendsto_pi_nhds.mpr hlim
  let l := fun i => WilsonData.physicalLabel T (k i).val
  have h₁ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) ((sitesCont S l ha op hp).tendsto.comp he)
  have h₂ := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) ((sitesCont Z l ha op hp).tendsto.comp he)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [he.eventually (fitsOpen op hp)] with j hj
  let u : Samples a b U Y K := ⟨⟨n,fun i => (⟨w j i,hq i j⟩,k i)⟩,hj⟩
  have h := tested u
  rw [Samples.points] at h
  exact Eq.symm h

theorem agreeFlat (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (tested : ∀ w : Samples a b U Y K, agrees A B u z (pointsOf T (w.word ha)))
    (h : above w) (hf : flat a b w) : agrees A B u z w := by
  apply releaseBy (agrees A B u z) (fun h d => moveAgreement S Z r ad h d)
    op hp zero _ (v := []) (w := w) (by simp [insideBox]) h hf
  intro l hl fl loc
  apply agreeLabels S Z sp (v := []) (w := l) _ (by simp [inLab]) ⟨hl,fl,loc⟩
  intro v hv hl
  let q := fun i => v.get i
  let y := fun i => place (q i).y (q i).h
  have mem (i) : q i ∈ v := List.get_mem _ _
  have ey (i) : eraseTime (y i) = (q i).y := by
    have e : eraseTime (place (q i).y (q i).h) = eraseTime (q i).y := by
      ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
    exact e.trans (eraseFlat (hv.2.1 _ (mem i)).1)
  have fit : Fits a b U y := by
    constructor
    · intro i; rw [placeTime]; exact (hv.2.1 _ (mem i)).2
    · intro i; rw [ey]; exact hv.2.2 _ (mem i)
    intro i j hij
    simpa only [y,placeTime] using
      (show (q i).h < (q j).h from List.pairwise_iff_get.mp hv.1.1 i j hij)
  choose k hk he using fun i => hl (q i) (mem i)
  have e := agreeSites S Z ha op dense tested (fun i => ⟨k i,hk i⟩) fit
  have key : atSites T (fun i => WilsonData.physicalLabel T (k i)) y = v := by
    unfold atSites
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    dsimp only [placeLetter]
    rw [he,ey,placeTime]
  rw [key] at e
  exact e

#print axioms agreeFlat
end SpectralTransfer

end

-- AgreeLine.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x y : T.Character} {H I : HilbertSpace} {A : WightmanTheory H T.labels}
    {B : WightmanTheory I T.labels} {u : H.carrier} {z : I.carrier}
    {v w : List (Letter T)} {a b : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C} {n : ℕ} {h : Fin n → ℝ}

theorem agreeLine (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (d : Fin n → ℝ) {ζ : ℂ} (hz : ζ ∈ pathZone h d)
    (hs : ∀ᶠ a : ℝ in 𝓝 0, agrees A B u z (chain T l p (fun i => h i-a*d i))) :
    agrees A B u z (chain T l (travel p d ζ) (fun i => h i-ζ.re*d i)) := by
  let s : Letter T → ℝ := fun a => Function.extend h d (fun _ => 0) a.h
  let v := chain T l p h
  have eq (u : ℂ) : v.map (along s u) =
      chain T l (travel p d u) (fun i => h i-u.re*d i) := by
    unfold v chain
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [along,s,hh.mono.injective.extend_apply,travel]
  have hv (u) (hu : u ∈ pathZone h d) : above (v.map (along s u)) := by
    rw [eq]
    exact chainAbove l _ hu
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  unfold agrees
  rw [← eq ζ]
  have ai := curveAnalytic S v s (pathOpen h d) hv u
  have bi := curveAnalytic Z v s (pathOpen h d) hv z
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa using ha
  have cmp : Set.EqOn
      (fun r => inner ℂ u (sharp A (v.map (along s r))))
      (fun r => inner ℂ z (sharp B (v.map (along s r)))) (pathZone h d) := by
    apply ai.eqOn_of_preconnected_of_frequently_eq bi (pathConnected h d) h0
    apply lim.frequently
    apply Eventually.frequently
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with a ha
    have ep : travel p d a = p := by ext i; simp [travel,pureTime]
    rw [eq,ep,Complex.ofReal_re]
    exact ha
  exact cmp hz

theorem agreeHeights (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier) (p : Points n)
    (ha : 0 ≤ a) (hb : a < b) (hh : Good h)
    (localGap : ∀ g, Good g → (∀ i, g i ∈ Set.Ioo a b) →
      agrees A B u z (chain T l p g)) :
    agrees A B u z (chain T l p h) := by
  obtain ⟨g,hg,hin⟩ := pickTimes ha hb n
  let d := fun i => g i - h i
  have h1 : (1:ℂ) ∈ pathZone g d := by simpa [pathZone,d] using hh
  have h0 : (0:ℂ) ∈ pathZone g d := by simpa [pathZone] using hg
  have ev : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ pathZone g d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen g d).mem_nhds (by simpa using h0))
  have ev' : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i-t*d i ∈ Set.Ioo a b := by
    rw [eventually_all]
    intro i
    exact (show Continuous fun t : ℝ => g i-t*d i by fun_prop).continuousAt
      (isOpen_Ioo.mem_nhds (by simpa using hin i))
  have eq : travel p d 1 = p := by ext i; simp [travel,pureTime]
  have hlim := agreeLine S Z l p hg d h1 (u := u) (z := z) (by
    filter_upwards [ev,ev'] with t ht ht'
    exact localGap _ ht ht')
  simpa [eq,d] using hlim

theorem agreeReal (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h)
    (hs : ∀ g, Good g → agrees A B u z (chain T l (basePoints p) g)) :
    agrees A B u z (chain T l p h) := by
  let d := fun i => time (p i)
  have hm : Complex.I ∈ pathZone h d := by simpa [pathZone] using hh
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  have ev : ∀ᶠ a : ℝ in 𝓝 0, (a:ℂ) ∈ pathZone h d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen h d).mem_nhds (by simpa using h0))
  have he : travel (basePoints p) d Complex.I = p := by
    ext i j
    by_cases e : j = timeAxis <;> simp [travel,basePoints,d,time,eraseTime,pureTime,e]
  have a := agreeLine S Z l (basePoints p) hh d hm (u := u) (z := z) (by
    filter_upwards [ev] with a ha
    exact hs _ ha)
  simpa [he] using a
theorem agreeChains (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (tested : ∀ w : Samples a b U rationalSites (basisTokens r),
      agrees A B u z (pointsOf T (w.word ha)))
    (l : Fin n → T.labels.carrier) (q : Points n) (hh : Good h) :
    agrees A B u z (chain T l q h) := by
  apply agreeReal S Z l q hh
  intro g hg
  apply agreeHeights S Z l _ ha hb hg
  intro k hk valid
  apply agreeFlat S Z r ad ha op hp zero rationalDense (tokenSpan r) tested (chainAbove _ _ hk)
  intro j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
  exact ⟨by simp [basePoints,time,eraseTime],valid i⟩
#print axioms agreeChains
end SpectralTransfer

end

-- Distinguish.lean
noncomputable section




open YangMills.Wilson.ObservablePhases YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x y : T.Character} {H I : HilbertSpace} {A : WightmanTheory H T.labels}
    {B : WightmanTheory I T.labels} {u : H.carrier} {z : I.carrier}
    {v w : List (Letter T)} {a b : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C} {n : ℕ} {h : Fin n → ℝ}

theorem vacuumSharp (S : PhaseSource T x H A) (hv : above v) :
    inner ℂ A.fields.vacuum.1 (sharp A v) = value S v := by
  have nil : above (T := T) [] := by simp [above,ordered]
  have eq : A.fields.vacuum.1 = sharp A [] := by
    simpa [regular,FieldSystem.vector] using sharpLimit S nil
  rw [eq,sharpGram S nil hv]
  rfl

theorem strictVacuum (S : PhaseSource T x H A) (l : Fin n → T.Tag)
    (p : Points n) (hv : Good (fun i => time (p i))) :
    T.correlation (some x) l p = inner ℂ A.fields.vacuum.1
      (sharp A (chain T (fun i => T.toLabel (l i).1 (l i).2)
        (basePoints p) (fun i => time (p i)))) := by
  rw [vacuumSharp S (chainAbove _ _ hv),chain,valueOfFn,← S.euclidean _ _ _ hv.mono]
  have e (i) : spatial (eraseTime (p i)) = spatial (p i) := by
    ext j

    simp [spatial,eraseTime]
  unfold Hierarchy.imaginaryTimes Hierarchy.spatialPoints
  simp [stamp,basePoints,e,
    show ∀ i, time (eraseTime (p i)) = 0 by intro i; simp [time,eraseTime],mul_comm]

theorem sampleVacuum (S : PhaseSource T x H A) (ha : 0 ≤ a) (w : Samples a b U Y K) :
    signature T x (w.word ha).w =
      inner ℂ A.fields.vacuum.1 (sharp A (pointsOf T (w.word ha))) := by
  have h := pointsAbove (T := T) (w.ordered ha)
  rw [vacuumSharp S h]
  exact readValue S _ h.1

def raiseTimes (p : Points n) (t : ℝ) : Points n :=
  WithLp.toLp 2 fun i => advance (t * height n i) (p i)

theorem raiseGood (p : Points n) (pos : ∀ i, 0 < time (p i))
    (hm : Monotone fun i => time (p i)) {t : ℝ} (ht : 0 < t) :
    Good (fun i => time (raiseTimes p t i)) := by
  have e (i) : time (raiseTimes p t i) = time (p i) + t * height n i := by
    simp [raiseTimes,time,advance]
  simp only [e]
  exact ⟨fun i => add_pos (pos i) (mul_pos ht ((heightGood n).pos i)),
    fun i j hij => add_lt_add_of_le_of_lt (hm hij.le) (mul_lt_mul_of_pos_left ((heightGood n).mono hij) ht)⟩

theorem breakTies (r : T.Reconstructed) (l : Fin n → T.Tag)
    (p : Points n) (hp : p ∈ WilsonFamily.separated n) (pos : ∀ i, 0 < time (p i))
    (same : ∀ v : Fin n → T.Tag, ∀ q : Points n, Good (fun i => time (q i)) →
      T.correlation (some x) v q = T.correlation (some y) v q) :
    T.correlation (some x) l p = T.correlation (some y) l p := by
  let π := Tuple.sort (fun i => time (p i))
  let q : Points n := WithLp.toLp 2 (p.ofLp ∘ π)
  have hq : q ∈ WilsonFamily.separated n := (show Function.Injective p.ofLp from hp).comp π.injective
  have h0 : raiseTimes q 0 = q := by ext i j; simp [raiseTimes,advance]
  have lim : Tendsto (raiseTimes q) (𝓝[>] 0) (𝓝 q) := by
    have h : Continuous (raiseTimes q) := by
      unfold raiseTimes advance
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      apply continuous_const.add
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro j
      by_cases hj : j = timeAxis <;> simp [hj] <;> fun_prop
    simpa only [h0] using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have result (z : T.Character) := ((r.smooth (some z) (l ∘ π)).continuousOn.continuousAt
    ((WilsonFamily.separated n).isOpen.mem_nhds hq)).tendsto.comp lim
  rw [← r.permutation _ _ _ hp π,← r.permutation (some y) _ _ hp π]
  apply tendsto_nhds_unique (result x)
  apply (result y).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (same _ _ (raiseGood q (fun i => pos (π i)) (Tuple.monotone_sort (fun i => time (p i))) ht)).symm

theorem catalogueSeparates (r : T.Reconstructed) (P : Phases T)
    (ad : D.AdjointOn T) (law : Law D T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0) :
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens r) =>
      signature T x (w.word ha).w) := by
  intro x y eq
  have same (n) (l : Fin n → T.Tag) (q : Points n) (hg : Good (fun i => time (q i))) :
      T.correlation (some x) l q = T.correlation (some y) l q := by
    rw [strictVacuum (P.source x) l q hg,strictVacuum (P.source y) l q hg]
    apply agreeChains (P.source x) (P.source y) r ad ha hb op hp zero _ _ _ hg
    intro w
    unfold agrees
    rw [← sampleVacuum (P.source x),← sampleVacuum (P.source y)]
    exact congrFun eq w
  apply positiveSeparate r law
  funext w
  unfold signature ObservablePhases.read
  apply breakTies r _ _ _ _ (same _)
  · change Function.Injective (fun i : Fin w.w.val.length => (w.w.val.get i).1)
    intro i j e
    let i' : Fin (w.w.val.map Prod.fst).length := ⟨i.val,by simp⟩
    let j' : Fin (w.w.val.map Prod.fst).length := ⟨j.val,by simp⟩
    have he : (w.w.val.map Prod.fst).get i' = (w.w.val.map Prod.fst).get j' := by
      simpa [i',j',List.get_eq_getElem] using e
    have hh := congrArg Fin.val (List.nodup_iff_injective_get.mp w.w.property he)
    exact Fin.ext hh
  · intro i
    exact w.positive _ (List.mem_map_of_mem (List.get_mem _ i))
#print axioms catalogueSeparates
end SpectralTransfer

end

-- Rapid.lean
noncomputable section




open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace SpectralTransfer
set_option maxHeartbeats 180000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rapidBound (f : SchwartzMap E ℂ) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖x‖^k * ‖iteratedFDeriv ℝ n f (x-y)‖ ≤ C * (1+‖y‖)^k := by
  let C := (2:ℝ)^k * (Finset.Iic (k,n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have h (x : E) : (1+‖x‖)^k * ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
    SchwartzMap.one_add_le_sup_seminorm_apply (m := (k,n)) le_rfl le_rfl f x
  refine ⟨C,le_trans (by positivity) (h 0),?_⟩
  intro x y
  have e : ‖x‖ ≤ (1+‖x-y‖)*(1+‖y‖) := by
    nlinarith [norm_sub_le x y,norm_sub_le (x-y) (-y),
      show ‖x‖ ≤ ‖x-y‖+‖y‖ by simpa using norm_add_le (x-y) y,
      mul_nonneg (norm_nonneg (x-y)) (norm_nonneg y)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e k) (norm_nonneg _))
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

def rapidWeight (y : ℕ → E) (i : ℕ) := (1/2:ℝ)^i / (1+‖y i‖)^i

omit [NormedSpace ℝ E] in
theorem weightSum (y : ℕ → E) (k : ℕ) :
    Summable fun i => rapidWeight y i * (1+‖y i‖)^k := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop k] with i e
  unfold rapidWeight
  rw [Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) e) (by positivity)

def rapidPart (y : ℕ → E) (c : ℕ →ᵇ ℂ) (f : SchwartzMap E ℂ) (i : ℕ) (x : E) :=
  (c i * (rapidWeight y i:ℂ)) • f (x-y i)

theorem rapidEst (y : ℕ → E) (c : ℕ →ᵇ ℂ) (f : SchwartzMap E ℂ) (k n : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ i x,
      ‖x‖^k * ‖iteratedFDeriv ℝ n (rapidPart y c f i) x‖ ≤ a i := by
  obtain ⟨C,hc,bound⟩ := rapidBound f k n
  refine ⟨_,(weightSum y k).mul_left (‖c‖ * C),?_⟩
  intro i x
  have hw : 0 ≤ rapidWeight y i := by unfold rapidWeight; positivity
  have h : ContDiff ℝ n (fun x => f (x-y i)) := (f.smooth n).comp (contDiff_id.sub contDiff_const)
  unfold rapidPart
  rw [iteratedFDeriv_const_smul_apply' h.contDiffAt,iteratedFDeriv_comp_sub,
    norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
  calc
    _ = (‖c i‖ * rapidWeight y i) * (‖x‖^k * ‖iteratedFDeriv ℝ n f (x-y i)‖) := by ring
    _ ≤ (‖c‖ * rapidWeight y i) * (C * (1+‖y i‖)^k) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) hw)
        (bound _ _) (by positivity) (by positivity)
    _ = _ := by ring

theorem rapidSeries (y : ℕ → E) (c : ℕ →ᵇ ℂ) (f : SchwartzMap E ℂ) :
    ∃ g : SchwartzMap E ℂ, ∀ x, g x = ∑' i, rapidPart y c f i x := by
  let F := rapidPart y c f
  choose v sv hv using rapidEst y c f 0
  simp only [pow_zero,one_mul] at hv
  have sm (i : ℕ) : ContDiff ℝ ∞ (F i) :=
    ((f.smooth').comp (contDiff_id.sub contDiff_const)).const_smul _
  have h (k i : ℕ) (x) (_ : (k:ℕ∞) ≤ ⊤) : ‖iteratedFDeriv ℝ k (F i) x‖ ≤ v k i := hv _ _ _
  refine ⟨⟨fun x => ∑' i, F i x,contDiff_tsum sm (fun k _ => sv k) h,?_⟩,fun _ => rfl⟩
  intro k n
  obtain ⟨a,sa,ha⟩ := rapidEst y c f k n
  refine ⟨∑' i, a i,fun x => ?_⟩
  rw [iteratedFDeriv_tsum_apply sm (fun k _ => sv k) h le_top]
  have sn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hv n i x) (sv n)
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn) (by positivity : 0 ≤ ‖x‖^k)).trans
  rw [← tsum_mul_left]
  exact (sn.mul_left _).tsum_le_tsum (fun i => ha i x) sa
end SpectralTransfer

end

-- Envelope.lean
noncomputable section


open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem boundedCoefficients {a : ℕ → ℕ → ℂ}
    (summ : ∀ m, Summable (fun i => ‖a m i‖))
    (bound : ∀ c : ℕ →ᵇ ℂ, ∃ C, ∀ m, ‖∑' i, c i * a m i‖ ≤ C) :
    ∃ C, ∀ m i, ‖a m i‖ ≤ C := by
  have sn (m) (c : ℕ →ᵇ ℂ) : Summable fun i => ‖c i * a m i‖ := by
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ ((summ m).mul_left ‖c‖)
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (norm_nonneg _)
  let L (m) : (ℕ →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun c => ∑' i, c i * a m i
      map_add' := fun c d => by
        simp only [BoundedContinuousFunction.add_apply,add_mul]
        exact ((sn m c).of_norm.tsum_add (sn m d).of_norm)
      map_smul' := fun b c => by
        simp only [BoundedContinuousFunction.smul_apply,RingHom.id_apply,smul_eq_mul,
          mul_assoc,tsum_mul_left] }
  let U (m) : (ℕ →ᵇ ℂ) →L[ℂ] ℂ := (L m).mkContinuous (∑' i, ‖a m i‖) (by
    intro c
    rw [mul_comm,← tsum_mul_left]
    apply le_trans (norm_tsum_le_tsum_norm (sn m c))
    exact (sn m c).tsum_le_tsum (fun i => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (norm_nonneg _))
      ((summ m).mul_left ‖c‖))
  obtain ⟨C,hC⟩ := banach_steinhaus (g := U) bound
  refine ⟨C,fun m i => ?_⟩
  let f : C(ℕ,ℂ) := ⟨fun j => if j = i then 1 else 0,continuous_of_discreteTopology⟩
  have le (j) : ‖f j‖ ≤ 1 := by simp [f]; split <;> simp
  let c := BoundedContinuousFunction.mkOfBound f 2 (by
    intro j k
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [le j,le k]))
  have eq : U m c = a m i := by
    change ∑' j, (if j = i then (1:ℂ) else 0) * a m j = _
    simp [ite_mul]
  rw [← eq]
  exact ((U m).le_opNorm c).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr le)).trans (hC m))

variable [FiniteDimensional ℝ E]
    [mE : MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def shiftedIntegral (F : E → ℂ) (f : SchwartzMap E ℂ) (y : E) :=
  ∫ x, F x * f (x-y)

theorem shiftBound {F : E → ℂ} (hf : Continuous F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (f : SchwartzMap E ℂ) (y : E) :
    Integrable (fun x => F x * f (x-y)) ∧
    (∫ x, ‖F x * f (x-y)‖) ≤ M * ∫ x, ‖f x‖ := by
  have hp : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hi : Integrable (fun x => ‖f (x-y)‖) := by
    simpa only [sub_eq_add_neg] using f.integrable.norm.comp_add_right (-y)
  have b (x) : ‖F x * f (x-y)‖ ≤ M * ‖f (x-y)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hi' : Integrable (fun x => F x * f (x-y)) :=
    (hi.const_mul M).mono' (by fun_prop) (Eventually.of_forall b)
  refine ⟨hi',?_⟩
  have k := integral_mono hi'.norm (hi.const_mul M) b
  have e : (∫ x, ‖f (x-y)‖) = ∫ x, ‖f x‖ := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x => ‖f x‖) (-y)
  rwa [integral_const_mul,e] at k

theorem shiftEnvelope {F : ℕ → E → ℂ} (cf : ∀ n, Continuous (F n))
    (bf : ∀ n, ∃ M : ℝ, ∀ x, ‖F n x‖ ≤ M)
    (weak : ∀ g : SchwartzMap E ℂ, ∃ C : ℝ, ∀ n, ‖∫ x, F n x * g x‖ ≤ C)
    (f : SchwartzMap E ℂ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, ‖shiftedIntegral (F n) f y‖ ≤ C*(1+‖y‖)^k := by
  by_contra! fail
  choose m y bad using fun i => fail i (((i:ℝ)+1)/(1/2)^i) (by positivity)
  let a (j i : ℕ) := (rapidWeight y i : ℂ) * shiftedIntegral (F j) f (y i)
  have hw (i) : 0 < rapidWeight y i := by unfold rapidWeight; positivity
  have sw : Summable (rapidWeight y) := by simpa using weightSum y 0
  have summ (j) : Summable (fun i => ‖a j i‖) := by
    obtain ⟨M,hM⟩ := bf j
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (sw.mul_right (M * ∫ x, ‖f x‖))
    intro i
    simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (shiftBound (cf j) hM f (y i)).2) (hw i).le
  have bound (c : ℕ →ᵇ ℂ) : ∃ C, ∀ j, ‖∑' i, c i * a j i‖ ≤ C := by
    obtain ⟨g,hg⟩ := rapidSeries y c f
    obtain ⟨C,hC⟩ := weak g
    refine ⟨C,fun j => ?_⟩
    obtain ⟨M,hM⟩ := bf j
    let G (i : ℕ) (x : E) := (c i * (rapidWeight y i:ℂ)) * (F j x * f (x-y i))
    have hi (i) : Integrable (G i) := (shiftBound (cf j) hM f (y i)).1.const_mul _
    have hs : Summable fun i => ∫ x, ‖G i x‖ := by
      have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
        ((sw.mul_left ‖c‖).mul_right (M * ∫ x, ‖f x‖))
      intro i
      simp only [G,norm_mul,integral_const_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le]
      apply mul_le_mul (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm i) (hw i).le) _
        (integral_nonneg (fun _ => by positivity)) (mul_nonneg (norm_nonneg _) (hw i).le)
      simpa only [norm_mul] using (shiftBound (cf j) hM f (y i)).2
    have e : ∑' i, c i * a j i = ∫ x, F j x * g x := by
      trans ∑' i, ∫ x, G i x
      · simp only [G,integral_const_mul,a,shiftedIntegral,mul_assoc]
      rw [integral_tsum_of_summable_integral_norm hi hs]
      apply integral_congr_ae
      filter_upwards with x
      rw [hg,← tsum_mul_left]
      apply tsum_congr
      intro i
      unfold rapidPart G
      rw [smul_eq_mul]; ring
    rw [e]
    exact hC _
  obtain ⟨C,hC⟩ := boundedCoefficients summ bound
  obtain ⟨i,hi⟩ := exists_nat_gt C
  have h := hC (m i) i
  simp only [a,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le] at h
  have hb := mul_lt_mul_of_pos_left (bad i) (hw i)
  have e : rapidWeight y i * (((i:ℝ)+1)/(1/2)^i*(1+‖y i‖)^i) = (i:ℝ)+1 := by
    unfold rapidWeight
    field_simp
  rw [e] at hb
  linarith
#print axioms shiftEnvelope
end SpectralTransfer

end

-- Offset.lean
noncomputable section


open MeasureTheory Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def offset (f : SchwartzMap E ℂ) (y : E) : SchwartzMap E ℂ where
  toFun x := f (x-y)
  smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
  decay' k n := by
    obtain ⟨C,_,hc⟩ := rapidBound f k n
    exact ⟨C*(1+‖y‖)^k,fun x => by rw [iteratedFDeriv_comp_sub]; exact hc x y⟩

@[simp] theorem offsetApply (f : SchwartzMap E ℂ) (y x : E) : offset f y x = f (x-y) := rfl
@[simp] theorem offsetZero (f : SchwartzMap E ℂ) : offset f 0 = f := by ext; simp

theorem offsetCont [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ) : Continuous (offset f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  obtain ⟨C,hc,le⟩ := rapidBound f (k+1) n
  let M := C * (1+(‖p‖+1))^(k+1)
  let R := (2*M)/(ε/2)
  let F := iteratedFDeriv ℝ n f
  let G := fun y x : E => ‖x‖^k * ‖F (x-y) - F (x-p)‖
  have co : Continuous F := (f.smooth n).continuous_iteratedFDeriv le_rfl
  have ev : ∀ᶠ y in 𝓝 p, ∀ x ∈ Metric.closedBall (0:E) R, G y x < ε/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    have cont : Continuous (fun q : E × E => G q.1 q.2) := by unfold G; fun_prop
    exact cont.continuousAt (gt_mem_nhds (by simp [G,he]))
  filter_upwards [ev,continuous_norm.continuousAt (gt_mem_nhds (lt_add_one ‖p‖))] with y hy h
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos he).le
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((offset f y : E → ℂ) - (offset f p : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((offset f y).smooth _).contDiffAt ((offset f p).smooth _).contDiffAt]
  have e (q : E) : iteratedFDeriv ℝ n (offset f q) x = F (x-q) :=
    iteratedFDeriv_comp_sub _ _ _
  rw [e,e]
  by_cases hx : ‖x‖ ≤ R
  · exact (hy x (by simpa using hx)).le
  have aux (z : E) (hz : ‖z‖ ≤ ‖p‖+1) : ‖x‖^(k+1) * ‖F (x-z)‖ ≤ M :=
    (le x z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) hc)
  have big : 2*M < ‖x‖*(ε/2) := (div_lt_iff₀ (half_pos he)).mp (lt_of_not_ge hx)
  have pos : 0 < ‖x‖ := lt_of_le_of_lt (by unfold R M; positivity) (lt_of_not_ge hx)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,← pow_succ']
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
  rw [mul_add]
  exact (add_le_add (aux y h.le) (aux p (lt_add_one _).le)).trans (by linarith)
#print axioms offsetCont
end SpectralTransfer

end

-- Surface.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def displaced (f : Fin n → TestFunction) (p : Points n) := fun i => offset (f i) (p i)

theorem tensorOffset (f : Fin n → TestFunction) (p q : Points n) :
    Hierarchy.tensorTest (displaced f p) q = Hierarchy.tensorTest f (q-p) := rfl

theorem packDiff (x y p q : Points n) : pack x y - pack p q = pack (x-p) (y-q) := by
  ext i
  cases i using Fin.addCases <;> simp

theorem packNorm (x y : Points n) : ‖pack x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have e := (packed n).norm_map (WithLp.toLp 2 (x,y))
  change ‖pack x y‖ = _ at e
  rw [e,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem displacedGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (F : JointTest (n+n))
    (hf : ∀ q, F q = Hierarchy.tensorTest (twin conjugateTest f g) q) (p q : Points n) :
    inner ℂ (physical A l (displaced f p)) (physical A l (displaced g q)) =
      S.surface _ (twin A.adjointLabel l l) (offset F (pack p q)) := by
  obtain ⟨G,hg,eg⟩ := S.tensor _ (twin A.adjointLabel l l)
    (twin conjugateTest (displaced f p) (displaced g q))
  rw [← vacuumTwin S,← eg]
  have e : G = offset F (pack p q) := by
    ext1 w
    obtain ⟨v,rfl⟩ := (packed n).surjective w
    change G (pack v.fst v.snd) = offset F (pack p q) (pack v.fst v.snd)
    rw [hg,tensorPair,offsetApply,packDiff,hf,tensorPair,tensorOffset,tensorOffset]
  rw [e]

theorem displacedCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) : Continuous (fun p => physical A l (displaced f p)) := by
  obtain ⟨F,hf,_⟩ := S.tensor _ (twin A.adjointLabel l l) (twin conjugateTest f f)
  have h := (S.surface _ (twin A.adjointLabel l l)).continuous.comp ((offsetCont F).comp (packCont n))
  apply continuous_iff_continuousAt.mpr
  intro p
  apply gramTendsto (H := H)
  · simp only [displacedGram S l f f F hf]
    exact (h.comp (continuous_id.prodMk continuous_id)).continuousAt
  simp only [displacedGram S l f f F hf]
  exact (h.comp (continuous_const.prodMk continuous_id)).continuousAt

def waveN (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (j : ℕ) := lineWave S l h ((scaleN j).val*Complex.I)

theorem waveCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (j : ℕ) : Continuous (waveN S l h j) :=
  lineCont S l hh (by simp [upper,(scaleN j).property])

theorem waveBd (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (j : ℕ) : ∃ M, ∀ p, ‖waveN S l h j p‖ ≤ M := by
  obtain ⟨B,_,hb⟩ := lineBound S l hh
    (show ((scaleN j).val:ℂ)*Complex.I ∈ upper by simp [upper,(scaleN j).property])
  exact ⟨B,hb.self_of_nhds⟩

theorem waveLim (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (F : JointTest n) :
    Tendsto (fun j => ∫ p, waveN S l h j p * F p) atTop (𝓝 (S.surface n l F)) := by
  have hlim : Tendsto (fun j => (scaleN j).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scaleLimit,Eventually.of_forall fun j => (scaleN j).property⟩
  simpa only [waveN,onSlice,Function.comp_def] using (S.boundary _ l h hh F).comp hlim

theorem waveEnvelope (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (F : JointTest n) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j y,
      ‖shiftedIntegral (waveN S l h j) F y‖ ≤ M * (1+‖y‖)^k := by
  apply shiftEnvelope (waveCont S l hh) (waveBd S l hh) _ F
  intro g
  simpa only [bddAbove_def,Set.forall_mem_range] using (waveLim S l hh g).norm.bddAbove_range

theorem displacementBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖physical A l (displaced f y)‖ ≤ M*(1+‖y‖)^k := by
  let L := twin A.adjointLabel l l
  obtain ⟨F,hf,_⟩ := S.tensor _ L (twin conjugateTest f f)
  obtain ⟨k,M,hm,bd⟩ := waveEnvelope S L (twinStrict (heightGood n)) F
  refine ⟨k,1+M*2^k,by positivity,fun y => ?_⟩
  have e : ‖physical A l (displaced f y)‖^2 ≤ M*(1+‖pack y y‖)^k := by
    rw [← show ‖inner ℂ (physical A l (displaced f y)) (physical A l (displaced f y))‖ =
        ‖physical A l (displaced f y)‖^2 by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)],
        displacedGram S l f f F hf]
    exact le_of_tendsto (waveLim S L (twinStrict (heightGood n)) (offset F (pack y y))).norm
      (Eventually.of_forall fun j => bd j (pack y y))
  have le : 1+‖pack y y‖ ≤ 2*(1+‖y‖) := by nlinarith [packNorm y y,norm_nonneg y]
  have big : (1:ℝ) ≤ (1+‖y‖)^k := one_le_pow₀ (by simp)
  rw [add_mul,one_mul,mul_assoc,← mul_pow]
  nlinarith [e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le k) hm)]
#print axioms displacementBound
end SpectralTransfer

end

-- Exchange.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

theorem growthInt (f : JointTest n) (C : ℝ) (k : ℕ) :
    Integrable (fun y => ‖f y‖ * (C*(1+‖y‖)^k)) := by
  have h : Integrable (fun y => (1+‖y‖)^k * ‖f y‖) := by
    simp only [add_pow,one_pow,Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    simpa only [one_mul,mul_right_comm] using (f.integrable_pow_mul volume (k-i)).mul_const (k.choose i:ℝ)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h.const_mul C

theorem packOffset (p : Points n) : ‖pack 0 p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [packNorm])

theorem shiftedContinuous {F : Points n → ℂ} (cf : Continuous F) {M : ℝ}
    (hm : ∀ p, ‖F p‖ ≤ M) (g : JointTest n) : Continuous (shiftedIntegral F g) := by
  have eq : shiftedIntegral F g = fun y => ∫ x, F (x+y) * g x := by
    funext y
    rw [shiftedIntegral,← integral_add_right_eq_self _ y]
    simp only [add_sub_cancel_right]
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M*‖g x‖)
  · exact Eventually.of_forall fun _ => (by fun_prop)
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  · exact g.integrable.norm.const_mul _
  exact Eventually.of_forall fun x => by
    apply Continuous.tendsto
    fun_prop

theorem smoothLimit (S : PhaseSource T x H A) (l : Fin (n+n) → T.labels.carrier)
    {d : Fin (n+n) → ℝ} (hd : StrictMono d) (F : JointTest (n+n)) (g : JointTest n) :
    Tendsto (fun j => ∫ y, g y * shiftedIntegral (waveN S l d j) F (pack 0 y))
      atTop (𝓝 (∫ y, g y * S.surface _ l (offset F (pack 0 y)))) := by
  obtain ⟨k,M,_,bd⟩ := waveEnvelope S l hd F
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖ * (M*(1+‖y‖)^k))
  · apply Eventually.of_forall
    intro j
    obtain ⟨_,h⟩ := waveBd S l hd j
    exact (g.continuous.mul ((shiftedContinuous (waveCont S l hd j) h F).comp
      ((packCont n).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro j
    filter_upwards with y
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [packOffset] using bd j (pack 0 y)
  · exact growthInt g M k
  exact Eventually.of_forall fun y => (waveLim S l hd (offset F (pack 0 y))).const_mul _

theorem shiftFubini {F : Points (n+n) → ℂ} (cf : Continuous F) {M : ℝ}
    (hm : ∀ p, ‖F p‖ ≤ M) (G : JointTest (n+n)) (g : JointTest n) :
    (∫ y, g y * shiftedIntegral F G (pack 0 y)) =
      ∫ p, F p * (∫ y, g y * G (p - pack 0 y)) := by
  let u := fun y p => g y * (F p * G (p - pack 0 y))
  have a : Continuous (fun z : Points n × Points (n+n) => u z.1 z.2) := by
    have cp : Continuous fun y : Points n => pack 0 y := (packCont n).comp (continuous_const.prodMk continuous_id)
    unfold u; fun_prop
  have hi : Integrable (Function.uncurry u) (volume.prod volume) := by
    apply (integrable_prod_iff a.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y => (shiftBound cf hm G (pack 0 y)).1.const_mul (g y)
    let b := fun y => ∫ p, ‖u y p‖
    have hb : AEStronglyMeasurable b :=
      (a.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    apply (g.integrable.norm.mul_const (M * ∫ x, ‖G x‖)).mono' hb
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [u,norm_mul,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_mul] using (shiftBound cf hm G (pack 0 y)).2
  trans ∫ y, ∫ p, u y p
  · simp only [u,integral_const_mul,shiftedIntegral]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold u; ring

theorem tensorSwap (k f g : Fin n → TestFunction) (p : Points (n+n)) :
    (∫ y, Hierarchy.tensorTest f y * Hierarchy.tensorTest (twin conjugateTest k g) (p-pack 0 y)) =
    (∫ y, Hierarchy.tensorTest g y * Hierarchy.tensorTest (twin conjugateTest k f) (p-pack 0 y)) := by
  obtain ⟨v,rfl⟩ := (packed n).surjective p
  have eq : packed n v = pack v.fst v.snd := rfl
  letI : Measure.IsNegInvariant (volume : Measure (Points n)) :=
    ⟨(LinearIsometryEquiv.neg ℝ : Points n ≃ₗᵢ[ℝ] Points n).measurePreserving.map_eq⟩
  rw [eq,← integral_sub_left_eq_self _ (volume : Measure (Points n)) v.snd]
  apply integral_congr_ae
  filter_upwards with y
  rw [packDiff,packDiff,tensorPair,tensorPair,sub_sub_cancel]
  ring

theorem boundarySwap (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (k f g : Fin n → TestFunction) :
    (∫ y, Hierarchy.tensorTest f y * inner ℂ (physical A l k) (physical A l (displaced g y))) =
    (∫ y, Hierarchy.tensorTest g y * inner ℂ (physical A l k) (physical A l (displaced f y))) := by
  let L := twin A.adjointLabel l l
  have hd := twinStrict (heightGood n)
  obtain ⟨F,hf,_⟩ := S.tensor _ l f
  obtain ⟨G,hg,_⟩ := S.tensor _ l g
  obtain ⟨U,hu,_⟩ := S.tensor _ L (twin conjugateTest k g)
  obtain ⟨V,hv,_⟩ := S.tensor _ L (twin conjugateTest k f)
  have ek : displaced k 0 = k := by funext i; simp [displaced]
  have a := smoothLimit S L hd U F
  have b := smoothLimit S L hd V G
  unfold L at a b
  simp only [← displacedGram S l k g U hu,← displacedGram S l k f V hv,ek] at a b
  simp only [hf,hg] at a b
  have a0 := funext hf
  have b0 := funext hg
  apply tendsto_nhds_unique a
  apply b.congr'
  filter_upwards with j
  obtain ⟨_,hm⟩ := waveBd S L hd j
  rw [← a0,← b0,shiftFubini (waveCont S L hd j) hm V G,shiftFubini (waveCont S L hd j) hm U F]
  simp only [hf,hg,hu,hv,tensorSwap k g f]
#print axioms boundarySwap
end SpectralTransfer

end

-- SmearSwap.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def folded (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (y : Points n) :=
  Hierarchy.tensorTest f y • physical A l (displaced g y)

theorem foldInt (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) : Integrable (folded A l f g) := by
  obtain ⟨F,hf,_⟩ := S.tensor _ l f
  obtain ⟨k,M,_,bd⟩ := displacementBound S l g
  unfold folded
  rw [← show ⇑F = Hierarchy.tensorTest f from funext hf]
  apply (growthInt F M k).mono' (F.continuous.smul (displacedCont S l g)).aestronglyMeasurable
  filter_upwards with y
  change ‖F y • physical A l (displaced g y)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

theorem foldSwap (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) :
    (∫ y, folded A l f g y) = ∫ y, folded A l g f y := by
  let w := (∫ y, folded A l f g y) - ∫ y, folded A l g f y
  have h (k) : inner ℂ (physical A l k) w = 0 := by
    unfold w
    rw [inner_sub_right,← integral_inner (foldInt S l f g),
      ← integral_inner (foldInt S l g f)]
    simp only [folded,inner_smul_right]
    exact sub_eq_zero.mpr (boundarySwap S l k f g)
  have e (f' g') : inner ℂ w (∫ y, folded A l f' g' y) = 0 := by
    rw [← integral_inner (foldInt S l f' g')]
    have he (y) : inner ℂ w (folded A l f' g' y) = 0 := by
      rw [folded,inner_smul_right,← inner_conj_symm,h,map_zero,mul_zero]
    simp only [he,integral_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (inner_sub_right w _ _).trans (by rw [e,e,sub_zero])

def realPacket (r : Width) (p : Points n) := fun i => site r (p i) 0 0

theorem packetShift (r : Width) (p : Points n) :
    displaced (realPacket r 0) p = realPacket r p := by
  funext i
  ext1 x
  change ((r.val:ℂ)^4)⁻¹ * Complex.exp (gaussianPhase (rate r) 0 (pureTime 0) 0 (x-p i)) =
    ((r.val:ℂ)^4)⁻¹ * Complex.exp (gaussianPhase (rate r) (p i) (pureTime 0) 0 x)
  simp [gaussianPhase]

theorem bellMoment (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (C : ℝ) (k : ℕ) :
    Integrable (fun y : Points n => ‖bell y‖ * (C*(1+‖y‖)^k)) := by
  obtain ⟨F,hF,_⟩ := S.tensor _ l (realPacket ⟨1,zero_lt_one⟩ 0)
  let r := fun _ : Fin n => (⟨1,zero_lt_one⟩ : Width)
  have e (y : Points n) : F y = bell y := by
    have m : dilate r y = y := by ext i; simp [dilate_apply,r]
    have a := weightValue r 0 (fun _ => 0) y
    rw [m,add_zero,det_dilate] at a
    rw [hF]
    simpa [r,weights,Hierarchy.tensorTest,realPacket] using a
  simpa only [e] using growthInt F C k

theorem gaussApprox (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (u : H.carrier)
    (ev : ∀ r (p : Points n), inner ℂ u (physical A l (realPacket r p)) = 0) :
    inner ℂ u (physical A l f) = 0 := by
  let F := fun p => inner ℂ u (physical A l (displaced f p))
  have co : Continuous F := continuous_const.inner (𝕜 := ℂ) (displacedCont S l f)
  have e (r : Width) : (∫ p : Points n, F (r.val • p) * bell p) = 0 := by
    have eq := congrArg (fun v => inner ℂ u v) (foldSwap S l (realPacket r 0) f)
    rw [← integral_inner (foldInt S l _ _),← integral_inner (foldInt S l _ _)] at eq
    simp only [folded,inner_smul_right,packetShift,ev,mul_zero,integral_zero] at eq
    have a := changeWidths (fun _ => r) 0 (fun _ => 0) F co
    have es (p : Points n) : dilate (fun _ => r) p = r.val • p := by ext i; simp [dilate_apply]
    simp only [es,add_zero] at a
    rw [← a]
    simpa only [F,mul_comm,weights,realPacket,Hierarchy.tensorTest] using eq
  obtain ⟨k,M,hm,bd⟩ := displacementBound S l f
  have hl : Tendsto (fun j => ∫ p : Points n, F ((scaleN j).val • p) * bell p) atTop
      (𝓝 (∫ p : Points n, F 0 * bell p)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p => ‖bell p‖ * (‖u‖*M*(1+‖p‖)^k))
    · apply Eventually.of_forall
      intro j
      have hj : Continuous (fun p : Points n => F ((scaleN j).val • p)) := by fun_prop
      exact
        hj.aestronglyMeasurable.mul
          (bellIntegrable (n := n)).aestronglyMeasurable
    · filter_upwards [scaleLimit.eventually (gt_mem_nhds zero_lt_one)] with j hj
      filter_upwards with p
      rw [norm_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have le : ‖(scaleN j).val • p‖ ≤ ‖p‖ := by
        rw [norm_smul,Real.norm_of_nonneg (scaleN j).property.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hj.le
      apply le_trans (norm_inner_le_norm _ _)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (bd _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) _) hm)
    · exact bellMoment S l _ _
    filter_upwards with p
    have lim : Tendsto (fun j => (scaleN j).val • p) atTop (𝓝 0) := by simpa using scaleLimit.smul_const p
    exact ((co.tendsto 0).comp lim).mul_const _
  rw [integral_const_mul,bellIntegral,mul_one] at hl
  have z := tendsto_nhds_unique hl ((tendsto_const_nhds (x := (0:ℂ))).congr'
    (Eventually.of_forall fun j => (e (scaleN j)).symm))
  have e0 : displaced f 0 = f := by funext i; simp [displaced]
  simpa only [F,e0] using z
#print axioms gaussApprox
end SpectralTransfer

end

-- SliceFit.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def fitVector (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) := regular A (chain T l p h) σ

def average (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) :=
  ∫ y : Points n, bell y • sharp A (chain T l (σ.val • y+p) h)

theorem chainState (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) : state A l h 1 p = sharp A (chain T l p h) := by
  unfold state row chain
  simp

theorem chainCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (hh : Good h) :
    Continuous (fun p => sharp A (chain T l p h)) := by
  simp_rw [← chainState]; exact stateCont S l hh zero_lt_one

theorem chainBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (hh : Good h) :
    ∃ M, 0 ≤ M ∧ ∀ p, ‖sharp A (chain T l p h)‖ ≤ M := by
  obtain ⟨M,bd⟩ := stateBound S l hh zero_lt_one
  refine ⟨M,(norm_nonneg _).trans (bd 0),?_⟩
  simpa only [chainState] using bd

theorem avgInt (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) (σ : Width) :
    Integrable (fun y : Points n => bell y • sharp A (chain T l (σ.val • y+p) h)) := by
  obtain ⟨M,_,bd⟩ := chainBound S l hh
  have cf : Continuous (fun y : Points n => sharp A (chain T l (σ.val • y+p) h)) :=
    (chainCont S l hh).comp (show Continuous (fun y : Points n => σ.val • y+p) by fun_prop)
  have meas : AEStronglyMeasurable
      (fun y : Points n => bell y • sharp A (chain T l (σ.val • y+p) h)) :=
    (bellIntegrable (n := n)).aestronglyMeasurable.smul cf.aestronglyMeasurable
  apply (bellIntegrable.norm.mul_const M).mono' meas
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

theorem avgLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) :
    Tendsto (fun j => average A l h p (scaleN j)) atTop (𝓝 (sharp A (chain T l p h))) := by
  have e : (∫ y : Points n, bell y • sharp A (chain T l p h)) = sharp A (chain T l p h) := by
    rw [integral_smul_const,bellIntegral,one_smul]
  rw [← e]
  obtain ⟨M,_,bd⟩ := chainBound S l hh
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖bell y‖*M)
  · exact Eventually.of_forall fun j => (avgInt S l hh p (scaleN j)).aestronglyMeasurable
  · exact Eventually.of_forall fun j => Eventually.of_forall fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
  · exact bellIntegrable.norm.mul_const _
  filter_upwards with y
  have hy : Tendsto (fun j => (scaleN j).val • y+p) atTop (𝓝 p) := by
    simpa using (scaleLimit.smul_const y).add_const p
  exact tendsto_const_nhds.smul (((chainCont S l hh).tendsto p).comp hy)

theorem fitPhysical (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) :
    fitVector A l h p σ = physical A l (fun i => site σ (p i) (h i) Complex.I) := by
  unfold fitVector regular chain physical
  rw [List.map_ofFn]
  rfl

theorem fitGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p q : Points n) (σ τ : Width) :
    inner ℂ (fitVector A l h p σ) (fitVector A l h q τ) =
      inner ℂ (average A l h p σ) (average A l h q τ) := by
  let d := twin Neg.neg h h
  let L := twin A.adjointLabel l l
  let f := fun i => site σ (p i) (h i) Complex.I
  let g := fun i => site τ (q i) (h i) Complex.I
  let w := twin id (fun _ : Fin n => σ) (fun _ => τ)
  have tests : twin conjugateTest f g =
      fun i => site (w i) (pack p q i) (d i) Complex.I := by
    funext i
    cases i using Fin.addCases <;> simp [w,d,f,g,turnSite]
  have hd : StrictMono d := twinStrict hh
  have hg : Integrable (fun u => lineWave S L d Complex.I (dilate w u + pack p q) * bell u) := by
    obtain ⟨B,_,hb⟩ := lineBound S L hd (show Complex.I ∈ upper by simp [upper])
    apply (bellIntegrable.norm.const_mul B).mono'
      (((lineCont S L hd (by simp [upper])).comp
        ((dilate w).continuous_of_finiteDimensional.add continuous_const)).aestronglyMeasurable.mul
        bellIntegrable.aestronglyMeasurable)
    filter_upwards with u
    change ‖lineWave S L d Complex.I (dilate w u + pack p q) * bell u‖ ≤ _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb.self_of_nhds _) (norm_nonneg _)
  rw [fitPhysical,fitPhysical,← vacuumTwin S l f g,tests,siteIntegral S L w _ hd,
    packIntegral _ hg,average,average,pairIntegral (H := H) (avgInt S l hh p σ) (avgInt S l hh q τ)]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  have eq : dilate w (pack a b) + pack p q = pack (σ.val • a+p) (τ.val • b+q) := by
    ext i
    cases i using Fin.addCases <;> simp [w,dilate_apply]
  have e : bell (pack a b) = conj (bell a) * bell b := by
    simp only [bell,← Complex.ofReal_pow,packNorm,Complex.ofReal_add,← Complex.exp_conj,
      map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_add,mul_add]
  have pair := stateGram S l hh zero_lt_one (σ.val • a+p) (τ.val • b+q)
  simp only [chainState,one_mul,Complex.ofReal_one] at pair
  rw [inner_smul_left,inner_smul_right,eq,e]
  unfold L d
  rw [pair]
  ring

theorem fitAverage (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) (σ : Width) :
    fitVector A l h p σ = average A l h p σ := by
  let v := fitVector A l h p σ
  let w := average A l h p σ
  have eq (q) : inner ℂ (sharp A (chain T l q h)) v =
      inner ℂ (sharp A (chain T l q h)) w := by
    have hf := (sharpLimit S (chainAbove l q hh)).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    have ha := (avgLimit S l hh q).inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))
    exact tendsto_nhds_unique hf (ha.congr' (Eventually.of_forall fun j =>
      (fitGram S l hh q p (scaleN j) σ).symm))
  have hv : inner ℂ w v = inner ℂ w w := by
    rw [← inner_conj_symm w v,← inner_conj_symm w w]
    apply congrArg (starRingEnd ℂ)
    change inner ℂ v (average A l h p σ) = inner ℂ w (average A l h p σ)
    rw [average,← integral_inner (avgInt S l hh p σ),← integral_inner (avgInt S l hh p σ)]
    apply integral_congr_ae
    filter_upwards with a
    rw [inner_smul_right,inner_smul_right,← inner_conj_symm v,← inner_conj_symm w,eq]
  have ev : inner ℂ v v = inner ℂ w w := fitGram S l hh p p σ σ
  have z : ‖w-v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),hv,← inner_self_eq_norm_sq (𝕜 := ℂ) v,ev,inner_self_eq_norm_sq]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
#print axioms fitAverage
end SpectralTransfer

end

-- Modulation.lean
noncomputable section


open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def jointPhase (a : ℝ) (y v : E) (p : E × ℝ) :=
  gaussianPhase a y v (p.2 * Complex.I) p.1 - (1+a*‖v‖^2:ℂ) * p.2^2

omit [FiniteDimensional ℝ E] in
theorem jointTemp (a : ℝ) (y v : E) : Function.HasTemperateGrowth (jointPhase a y v) := by
  have g : Function.HasTemperateGrowth (fun p : E × ℝ => p.1-y) :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const _)
  have q : Function.HasTemperateGrowth (fun p : E × ℝ => (‖p.1-y‖:ℂ)^2) := by
    simp only [← Complex.ofReal_pow]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp ((Function.hasTemperateGrowth_norm_sq E).comp g)
  have l : Function.HasTemperateGrowth (fun p : E × ℝ => (inner ℝ v (p.1-y):ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp ((innerSL ℝ v).hasTemperateGrowth.comp g)
  have r : Function.HasTemperateGrowth (fun p : E × ℝ => (p.2:ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (ContinuousLinearMap.snd ℝ E ℝ).hasTemperateGrowth
  have i := r.mul (Function.HasTemperateGrowth.const Complex.I)
  unfold jointPhase gaussianPhase
  simp only [sq] at q ⊢
  exact ((Function.HasTemperateGrowth.const (-(a:ℂ))).mul
    ((q.sub (((Function.HasTemperateGrowth.const (2:ℂ)).mul i).mul l)).add
      ((i.mul i).mul (Function.HasTemperateGrowth.const ((‖v‖:ℂ)*‖v‖))))).sub
      ((Function.HasTemperateGrowth.const (1+a*((‖v‖:ℂ)*‖v‖):ℂ)).mul (r.mul r))

omit [FiniteDimensional ℝ E] in
theorem jointFast {a : ℝ} (ha : 0 < a) (y v : E) (k : ℕ) :
    ∃ B : ℝ, ∀ p : E × ℝ, (1+‖p‖)^k * Real.exp (jointPhase a y v p).re ≤ B := by
  obtain ⟨C,hc⟩ := expQuadratic ha y v 0 k
  obtain ⟨D,hd⟩ := expQuadratic (show (0:ℝ) < 1 by norm_num) (0:ℝ) 0 0 k
  refine ⟨max C D,fun p => ?_⟩
  have e : (jointPhase a y v p).re = -a*‖p.1-y‖^2-p.2^2 := by
    unfold jointPhase
    rw [Complex.sub_re,gaussianRe]
    simp [← Complex.ofReal_pow]
    ring
  rw [e,Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h]
    apply le_max_of_le_right
    apply le_trans _ (hd p.2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,gaussianRe]
    simp [Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg ha.le (sq_nonneg ‖p.1-y‖)]
  rw [max_eq_left h]
  apply le_max_of_le_left
  apply le_trans _ (hc p.1)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,gaussianRe]
  simpa using sub_le_self (-a * ‖p.1-y‖^2) (sq_nonneg p.2)

def jointGaussian {a : ℝ} (ha : 0 < a) (y v : E) : SchwartzMap (E × ℝ) ℂ where
  toFun p := Complex.exp (jointPhase a y v p)
  smooth' := (jointTemp a y v).1.cexp
  decay' k n := by
    simpa only [smul_eq_mul,mul_one] using weightedDecay _ (jointTemp a y v)
      (jointFast ha y v) n (fun _ => (1:ℂ)) (Function.HasTemperateGrowth.const _) k

theorem modulatedCont {a : ℝ} (ha : 0 < a) (y v : E) :
    Continuous (fun r : ℝ => gaussianTest ha y v (r*Complex.I)) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have iso : Isometry L := by
    apply Isometry.of_dist_eq
    intro x z
    change dist (x,(0:ℝ)) (z,0) = dist x z
    simp [Prod.dist_eq]
  let K := SchwartzMap.compCLMOfAntilipschitz ℂ (F := ℂ) L.hasTemperateGrowth iso.antilipschitz
  let c := fun r : ℝ => Complex.exp ((1+a*‖v‖^2:ℂ) * r^2)
  have eq (r : ℝ) : gaussianTest ha y v (r*Complex.I) =
      (c r) • K (offset (jointGaussian ha y v) (0,-r)) := by
    ext1 x
    change Complex.exp _ = c r * Complex.exp (jointPhase a y v ((x,0)-(0,-r)))
    simp only [c,← Complex.exp_add,jointPhase,Prod.fst_sub,Prod.snd_sub,sub_zero,
      zero_sub,neg_neg,add_sub_cancel]
  simp_rw [eq]
  exact (show Continuous c by unfold c; fun_prop).smul
    (K.continuous.comp ((offsetCont _).comp (continuous_const.prodMk continuous_neg)))
#print axioms modulatedCont
end SpectralTransfer

end

-- RealFit.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

theorem fitZero (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) : fitVector A l 0 p σ = physical A l (realPacket σ p) := by
  rw [fitPhysical]
  have eq : (fun i => site σ (p i) 0 Complex.I) = realPacket σ p := by
    funext i
    ext1 y
    change _ * Complex.exp (gaussianPhase (rate σ) (p i) (pureTime 0) Complex.I y) =
      _ * Complex.exp (gaussianPhase (rate σ) (p i) (pureTime 0) 0 y)
    have z : pureTime 0 = 0 := by ext i; simp [pureTime]
    simp [z,gaussianPhase]
  exact congrArg (physical A l) eq

theorem shiftedGaussian (σ : Width) (p : Points n) (h : Fin n → ℝ) (t : ℝ) :
    Hierarchy.tensorTest (fun i => site σ (p i) (t*h i) Complex.I) =
    ⇑(((((σ.val:ℂ)^4)⁻¹)^n) • gaussianTest (ratePos σ) p (slide h 1) (t*Complex.I)) := by
  funext x
  simp only [smul_apply,smul_eq_mul,gaussianTensor,Hierarchy.tensorTest]
  have eq (i) : site σ (p i) (t*h i) Complex.I (x i) =
      (((σ.val:ℂ)^4)⁻¹) * gaussianTest (ratePos σ) (p i) (slide h 1 i) (t*Complex.I) (x i) := by
    have ev : pureTime (t*h i) = t • slide h 1 i := by
      ext j; by_cases hj : j = timeAxis <;> simp [pureTime,slide,hj]
    change _ * Complex.exp (gaussianPhase _ _ _ _ _) = _ * Complex.exp (gaussianPhase _ _ _ _ _)
    rw [ev]
    congr 2
    simp only [gaussianPhase,real_inner_smul_left,Complex.ofReal_mul,norm_smul,← Complex.ofReal_pow,
      mul_pow,Real.norm_eq_abs,sq_abs]
    push_cast
    ring
  simp only [eq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem fitPairCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) (g h : Fin n → ℝ) :
    Continuous (fun t : ℝ => inner ℂ (fitVector A l (fun i => t*g i) p σ)
      (fitVector A l (fun i => t*h i) p σ)) := by
  let L := twin A.adjointLabel l l
  let d := twin Neg.neg g h
  let v := pack p p
  let F (t : ℝ) := ((((σ.val:ℂ)^4)⁻¹)^(n+n)) • gaussianTest (ratePos σ) v (slide d 1) (t*Complex.I)
  have co : Continuous F := (modulatedCont (ratePos σ) v (slide d 1)).const_smul ((((σ.val:ℂ)^4)⁻¹)^(n+n))
  apply ((S.surface _ L).continuous.comp co).congr
  intro t
  rw [Function.comp_apply,fitPhysical,fitPhysical,← vacuumTwin S]
  let s := fun i => site σ (p i) (t*g i) Complex.I
  let w := fun i => site σ (p i) (t*h i) Complex.I
  obtain ⟨G,hG,e⟩ := S.tensor _ L (twin conjugateTest s w)
  have eq : twin conjugateTest s w = fun i => site σ (v i) (t*d i) Complex.I := by
    funext i
    cases i using Fin.addCases <;> simp [s,w,v,d,turnSite]
  have key : G = F t := by
    ext1 x
    rw [hG,eq,shiftedGaussian]
  rw [← key,e]

theorem fitLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) (h : Fin n → ℝ) :
    Tendsto (fun t : ℝ => fitVector A l (fun i => t*h i) p σ)
      (𝓝[>] 0) (𝓝 (physical A l (realPacket σ p))) := by
  rw [← fitZero]
  apply gramTendsto (H := H)
  · simpa only [zero_mul,Pi.zero_def] using
      ((fitPairCont S l p σ h h).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  simpa only [zero_mul,mul_zero,Pi.zero_def] using
    ((fitPairCont S l p σ 0 h).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
#print axioms fitLimit
end SpectralTransfer

end

-- Density.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}
open YangMills.Wilson
variable {R : Maxwell.Reference G} {D : WilsonData R C} {a b : ℝ} {U : Set Spacetime}

def samplesV (A : WightmanTheory H T.labels) (r : T.Reconstructed)
    (ha : 0 ≤ a) (b : ℝ) (U : Set Spacetime)
    (w : Samples a b U rationalSites (basisTokens r)) :=
  sharp A (pointsOf T (w.word ha))

theorem sharpTotal (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (u : H.carrier) (ann : ∀ w, inner ℂ u (samplesV A r ha b U w) = 0) : u = 0 := by
  have all (n) (l : Fin n → T.labels.carrier) (q : Points n) (h) (hh : Good h) :
      inner ℂ u (sharp A (chain T l q h)) = 0 := by
    rw [← inner_zero_left (𝕜 := ℂ) (sharp A (chain T l q h))]
    apply agreeChains S S r ad ha hb op hp zero _ l q hh
    intro w
    exact (ann w).trans (inner_zero_left _).symm
  have hfit (n) (l : Fin n → T.labels.carrier) (q : Points n) (σ : Width) (h) (hh : Good h) :
      inner ℂ u (fitVector A l h q σ) = 0 := by
    rw [fitAverage S l hh,average,← integral_inner (avgInt S l hh q σ)]
    simp only [inner_smul_right,all n l _ h hh,mul_zero,integral_zero]
  have hphys (n) (l : Fin n → T.labels.carrier) (f) : inner ℂ u (physical A l f) = 0 := by
    apply gaussApprox S l f u
    intro σ q
    have lim := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
      (fitLimit S l q σ (height n))
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact (hfit _ _ _ _ _ ⟨fun i => mul_pos ht' ((heightGood n).pos i),
      fun _ _ hij => mul_lt_mul_of_pos_left ((heightGood n).mono hij) ht'⟩).symm
  let J := innerSL ℂ u
  have w1 := S.axioms.w1.domain
  have sub : A.fields.domain ≤ J.ker := by
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have e := hphys w.length (fun i => (w.get i).1) (fun i => (w.get i).2)
    simp only [physical,Prod.mk.eta,List.ofFn_get] at e
    exact e
  have result : u ∈ J.ker := closure_minimal (fun _ h => sub h) J.isClosed_ker (w1.denseDomain u)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp result

theorem catalogueDense (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0) :
    (Submodule.span ℂ (Set.range (samplesV A r ha b U))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  rw [Submodule.orthogonal_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  exact (sharpTotal S r ad ha hb op hp zero u
    (fun w => Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self w)) hu))
#print axioms sharpTotal
#print axioms catalogueDense
end SpectralTransfer

end

-- JointCut.lean
noncomputable section


open MeasureTheory YangMills Filter Topology ProbabilityTheory
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {H : HilbertSpace} {Λ : FieldLabels} {Q : WightmanTheory H Λ}
    {s t : ℝ} {B : Set Spacetime}

theorem orbitWindow (w0 : Q.W0) {v : H.carrier} (o : Orbit Q v)
    (hb : MeasurableSet B) (ht : 0 ≤ t) :
    inner ℂ v (Q.energyMomentum.projection B (o.V (-t:ℝ))) =
      ((∫ p in B, heat t p ∂Q.energyMomentum.diagonal v : ℝ):ℂ) := by
  let E := Q.energyMomentum
  let μ := (E.diagonal v).restrict B
  have cut (n : ℕ) : inner ℂ (E.projection (slab n) (E.projection B v)) (o.V (-t:ℝ)) =
      ((∫ p in slab n, Real.exp (-t*time p) ∂μ : ℝ):ℂ) := by
    have key := imaginaryAxis _ (complexMGF time (μ.restrict (slab n))) o.connected
      (by simpa using o.contains 0 le_rfl)
      (o.analytic (E.projection (slab n) (E.projection B v)))
      (fun z _ => slabMGF μ n z) (by
        intro a
        rw [o.realTime,← ContinuousLinearMap.comp_apply,E.intersection (slabMeas n) hb]
        unfold E μ
        rw [projectedChar w0 ((slabMeas n).inter hb),charFun_apply,
          Measure.restrict_restrict (slabMeas n)]
        unfold complexMGF
        apply integral_congr_ae
        filter_upwards with p
        simp [pureTime,EuclideanSpace.inner_single_right,time]
        ring_nf)
    have e := key (o.contains t ht)
    rw [complexMGF_ofReal] at e
    exact e
  have eq : (fun p => heat t p) =ᵐ[μ] fun p => Real.exp (-t*time p) := by
    filter_upwards [ae_restrict_of_ae (s := B) (coneSupport w0 v)] with p hp
    change ‖spatial p‖ ≤ time p at hp
    simp [heat,max_eq_left ((norm_nonneg _).trans hp)]
  have rhs := tendsto_setIntegral_of_monotone slabMeas slabMono
    (((heatInt μ ht).congr eq).integrableOn (s := ⋃ n,slab n))
  rw [slabAll,setIntegral_univ,← integral_congr_ae eq] at rhs
  have lim := (slabLimit E (E.projection B v)).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := o.V (-t:ℝ)))
  rw [← ContinuousLinearMap.adjoint_inner_left,Q.energyMomentum.selfAdjoint hb]
  exact tendsto_nhds_unique (lim.congr' (Eventually.of_forall cut))
    ((Complex.continuous_ofReal.tendsto _).comp rhs)

theorem heatWalk {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {A : WightmanTheory H T.labels} (S : Reconstruction.PhaseSource T x H A)
    {w : List (Letter T)} (hw : above w) (ht : 0 ≤ t) :
    heatOp A.energyMomentum t (sharp A w) = sharp A (w.map (upBy t)) := by
  let E := A.energyMomentum
  let v := sharp A w
  let u := (walk S hw).V (-t:ℝ)
  let f := heatOp E t
  have hi := heatInt (E.diagonal v) (add_nonneg ht ht)
  simp only [show heat (t+t) = fun p => heat t p * heat t p from funext (heatAdd t t)] at hi
  have e : inner ℂ (f v) u = inner ℂ (f v) (f v) := by
    unfold f
    rw [heatSymm E ht,heatSymm E ht,heatPair E v u (heatInt _ ht) (fun p => (heatRange ht p).1)
      ht hi (fun _ hb => orbitWindow S.axioms.w0 (walk S hw) hb ht),
      heatPair E v _ (heatInt _ ht) (fun p => (heatRange ht p).1) ht hi (heatCut E v ht)]
  have diag : ‖u‖^2 = ‖f v‖^2 := by
    unfold u f v E
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)
      (heatOp A.energyMomentum t (sharp A w)),walkValue,walkPair S hw ht ht,
      heatSymm _ ht,← ContinuousLinearMap.comp_apply,heatSemigroup _ ht ht,
      heatDiag _ _ (add_nonneg ht ht)]
    exact orbitLaplace S.axioms.w0 (walk S hw) (add_nonneg ht ht)
  have z : ‖f v-u‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),e,diag,inner_self_eq_norm_sq]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).trans (walkValue S hw t)

theorem heatFixed (w0 : Q.W0) {v : H.carrier} (hv : inner ℂ Q.fields.vacuum.1 v = 0)
    (ht : 0 < t) (fix : heatOp Q.energyMomentum t v = v) : v = 0 := by
  have eq : (∫ p, heat t p ∂Q.energyMomentum.diagonal v) = ‖v‖^2 := by
    have e := heatDiag Q.energyMomentum v ht.le
    rw [fix] at e
    simpa using (congrArg Complex.re e.symm).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  let μ := Q.energyMomentum.diagonal v
  have hi := (integrable_const (μ := μ) (1:ℝ)).sub (heatInt μ ht.le)
  have z : (∫ p, 1 - heat t p ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) (heatInt μ ht.le),integral_const,smul_eq_mul,
      mul_one,eq,massDiag,sub_self]
  have e := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun p => sub_nonneg.mpr (heatRange ht.le p).2) hi).mp z
  have no : ∀ᵐ p ∂μ, False := by
    filter_upwards [e,positiveSupport w0 v hv] with p hp hpos
    have lt : heat t p < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (lt_max_of_lt_left hpos))
    exact (sub_pos.mpr lt).ne' hp
  have zero : μ Set.univ = 0 := by simpa using ae_iff.mp no
  have norm := massDiag Q.energyMomentum v
  rw [Measure.real,zero] at norm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using norm.symm))
#print axioms heatWalk
#print axioms heatFixed
end SpectralTransfer

end

-- Differences.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}
open YangMills.Wilson
variable {R : Maxwell.Reference G} {D : WilsonData R C} {a b τ : ℝ} {U : Set Spacetime}

theorem vacuumPart (S : PhaseSource T x H A) {v : H.carrier} (ht : 0 < τ)
    (fix : heatOp A.energyMomentum τ v = v) :
    v = (inner ℂ A.fields.vacuum.1 v) • A.fields.vacuum.1 := by
  apply sub_eq_zero.mp
  apply heatFixed S.axioms.w0 _ ht
  · rw [map_sub,map_smul,fix,heatVacuum S.axioms ht.le]
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      S.axioms.w1.domain.normalizedVacuum]
  simp

def differencesV (A : WightmanTheory H T.labels) (r : T.Reconstructed)
    (ha : 0 ≤ a) (b : ℝ) (U : Set Spacetime) (τ : ℝ)
    (w : Samples a b U rationalSites (basisTokens r)) :=
  inc A (w.word ha) τ 0

theorem differencesDense (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ) :
    (Submodule.span ℂ (Set.range (differencesV A r ha b U τ))).topologicalClosure =
      complementSpace A := by
  apply le_antisymm
  · have sub : Submodule.span ℂ (Set.range (differencesV A r ha b U τ)) ≤ complementSpace A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      exact centeredInc S (w.ordered ha) ht.le
    exact closure_minimal (fun _ hw => sub hw) (innerSL ℂ A.fields.vacuum.1).isClosed_ker
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro v hv u hu
  have fix : heatOp A.energyMomentum τ u = u := by
    apply sub_eq_zero.mp
    apply sharpTotal S r ad ha hb op hp zero
    intro w
    have e := Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (f := differencesV A r ha b U τ) w)) hu
    have ez : upBy (T := T) 0 = id := by funext a; simp [upBy]
    simp only [differencesV,inc,shiftSharp,zero_add,ez,List.map_id,inner_sub_right] at e
    rw [inner_sub_left,heatSymm _ ht.le,samplesV,heatWalk S (pointsAbove (w.ordered ha)) ht.le]
    exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  change inner ℂ A.fields.vacuum.1 v = 0 at hv
  rw [vacuumPart S ht fix,inner_smul_left,hv,mul_zero]

#print axioms differencesDense
end SpectralTransfer

end

-- Witness.lean
noncomputable section


open YangMills YangMills.Wilson YangMills.Reconstruction YangMills.Wilson.ObservablePhases
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h δ : ℝ}
    {U : Set Spacetime} {values : PeriodPointTable C} {volumes : ℕ → ℕ}

/-- One and the same catalogue supplies the separating signatures, the total
family of local vectors, the centered generators and the mixed decay test. -/
theorem continuumWitness (c : ContinuumLimit D values volumes T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (hh : 0 < h) :
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens c.reconstruction) =>
      signature T x (w.word ha).w) ∧
    (Submodule.span ℂ (Set.range (samplesV T.theory c.reconstruction ha b U))).topologicalClosure = ⊤ ∧
    (Submodule.span ℂ (Set.range (differencesV T.theory c.reconstruction ha b U h))).topologicalClosure =
      complementSpace T.theory ∧
    (MixedDecayBound T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) h δ →
      SelectedPhaseDecayBound T.theory δ) := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact ⟨catalogueSeparates c.reconstruction P c.adjoints c.phaseCorrelations ha hb op hp zero,
    catalogueDense (selectedSource P) c.reconstruction c.adjoints ha hb op hp zero,
    differencesDense (selectedSource P) c.reconstruction c.adjoints ha hb op hp zero hh,
    continuumSamples c ha hb op hp zero hh⟩

#print axioms continuumWitness
end SpectralTransfer

end

-- ComplexForm.lean
noncomputable section


open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 235000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J] {v : J → PositiveWord C}

def rawEntry (T : Hierarchy C) (D : WilsonData R C) (v w : PositiveWord C)
    (h t : ℝ) (z : ℂ) (p : Option T.Character) :=
  z * ObservablePhases.read T p (crossWord D v w 0 t) +
  (-z) * ObservablePhases.read T p (crossWord D v w h t) +
  ((-z) * ObservablePhases.read T p (crossWord D v w 0 (t+h)) +
    z * ObservablePhases.read T p (crossWord D v w h (t+h)))

def rawQuadratic (T : Hierarchy C) (D : WilsonData R C) (v : J → PositiveWord C)
    (c : J → ℂ) (h t : ℝ) (p : Option T.Character) :=
  ∑ i, ∑ j, rawEntry T D (v i) (v j) h t (conj (c i) * c j) p

theorem rawGram (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    rawQuadratic T D v c h t (some x) =
      inner ℂ (packetVector A v c h 0) (packetVector A v c h t) := by
  unfold packetVector
  rw [sum_inner]
  simp only [rawQuadratic,inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold rawEntry inc
  rw [crossGram S ad (hv i) (hv j) le_rfl ht,crossGram S ad (hv i) (hv j) hh ht,
    crossGram S ad (hv i) (hv j) le_rfl (add_nonneg ht hh),
    crossGram S ad (hv i) (hv j) hh (add_nonneg ht hh),
    zero_add,inner_sub_left,inner_sub_right,inner_sub_right]
  ring

theorem imaginaryReading (T : Hierarchy C) (D : WilsonData R C)
    (v : J → PositiveWord C) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (fun p => (rawQuadratic T D v c h t p).im) := by
  simp only [rawQuadratic,Complex.im_sum]
  apply readSum (D := D)
  intro i
  apply readSum (D := D)
  intro j
  have im (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) :
      Reading T (fun p => (z * ObservablePhases.read T p (crossWord D (v i) (v j) s t)).im) := by
    have e : (fun p => (z * ObservablePhases.read T p (crossWord D (v i) (v j) s t)).im) =
        crossTerm T D (v i) (v j) s t (-Complex.I*z) := by
      funext p
      simp only [crossTerm,mul_assoc,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
    rw [e]
    exact crossReading T D (v i) (v j) hs ht _
  simp only [rawEntry,Complex.add_im]
  exact .add (.add (im _ _ le_rfl ht _) (im _ _ hh ht _))
    (.add (im _ _ le_rfl (add_nonneg ht hh) _) (im _ _ hh (add_nonneg ht hh) _))

theorem quadraticReal (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (p : Option T.Character) :
    rawQuadratic T D v c h t p = (quadratic T D v c h t p : ℂ) := by
  have zero (x : T.Character) : (rawQuadratic T D v c h t (some x)).im = 0 := by
    let S := P.source x
    have e := orbitWindow S.axioms.w0 (packetWalk S hv c hh) MeasurableSet.univ ht
    rw [(P.phaseTheory x).2.energyMomentum.univ,ContinuousLinearMap.id_apply] at e
    rw [rawGram S ad hv c hh ht,← packetWalkValue S hv c hh t,e,Complex.ofReal_im]
  apply Complex.ext
  · simp only [rawQuadratic,Complex.re_sum,rawEntry,Complex.add_re,Complex.ofReal_re]
    rfl
  rw [Complex.ofReal_im]
  cases p with
  | some x => exact zero x
  | none =>
    have e := (resolve r (imaginaryReading T D v c hh ht)).2
    simpa only [zero,integral_zero] using e.symm
#print axioms quadraticReal
end SpectralTransfer

end

-- Matched.lean
noncomputable section




open YangMills YangMills.Wilson YangMills.PerturbativeMatching
namespace SpectralTransfer
variable {G : GaugeGroup} {run : Construction G} (m : MatchedRun run)
    (p : ℕ → ℕ) (hp : StrictMono p) {a b h δ : ℝ} {U : Set Spacetime} {y : Spacetime}

/-- Exponential transfer on exactly the run's designated refinement.
    The local readings use only the unselected table on rational sites,
    with one token for each element of a basis in each grade. -/
theorem matchedTransfer (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h)
    (mix : MixedDecayBound (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h δ) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ :=
  continuumSamples (m.refinement p hp).continuum ha hb op hy zero hh mix

theorem matchedTail (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (hd : 0 ≤ δ)
    (mix : MixedTail (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h δ) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ := by
  let c := (m.refinement p hp).continuum
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (catalogue ha b U rationalSites (basisTokens c.reconstruction))
    (fun u => u.ordered ha)
  exact matchedTransfer m p hp ha hb op hy zero hh (fromTail c.reconstruction L hh.le hd mix)

theorem matchedDelay {t : ℝ} (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (ht : 0 < t) (hd : 0 ≤ δ)
    (mix : TableBound (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction))
        h t (Real.exp (-δ*t))) :
    SelectedPhaseDecayBound (run.refine p hp).hierarchy.theory δ := by
  let c := (m.refinement p hp).continuum
  obtain ⟨P⟩ := c.vacuumSectors
  let L := fromWick P c.adjoints (catalogue ha b U rationalSites (basisTokens c.reconstruction))
    (fun u => u.ordered ha)
  exact matchedTransfer m p hp ha hb op hy zero hh
    (delayToMixed c.reconstruction L hh ht hd (tableLocal mix))

theorem matchedOptimum {t : ℝ} (P : Reconstruction.Phases (run.refine p hp).hierarchy)
    (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) (ht : 0 ≤ t) :
    sSup (mixedRatios (run.refine p hp).hierarchy m.lattice
      (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h t)
      = (⨆ x, sectorNorm P ht x) ∧
    ‖restrictedHeat (selectedSource P).axioms ht‖ ≤
      sSup (mixedRatios (run.refine p hp).hierarchy m.lattice
        (catalogue ha b U rationalSites (basisTokens (m.refinement p hp).continuum.reconstruction)) h t) :=
  continuumOptimum (m.refinement p hp).continuum P ha hb op hy zero hh ht

/-- The same refinement supplies separation, totality, centering by
    differences, and the transfer. No auxiliary reconstruction is requested. -/
theorem matchedWitness (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) (hy : y ∈ U) (zero : time y = 0) (hh : 0 < h) :
    let T := (run.refine p hp).hierarchy
    let r := (m.refinement p hp).continuum.reconstruction
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens r) =>
      ObservablePhases.signature T x (w.word ha).w) ∧
    (Submodule.span ℂ (Set.range (samplesV T.theory r ha b U))).topologicalClosure = ⊤ ∧
    (Submodule.span ℂ (Set.range (differencesV T.theory r ha b U h))).topologicalClosure =
      complementSpace T.theory ∧
    (MixedDecayBound T m.lattice (catalogue ha b U rationalSites (basisTokens r)) h δ →
      SelectedPhaseDecayBound T.theory δ) :=
  continuumWitness (m.refinement p hp).continuum ha hb op hy zero hh

theorem matchedRate {t : ℝ} {v : PositiveWord run.family} (hv : chronological v)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (x : Option (run.refine p hp).hierarchy.Character) :
    let T := (run.refine p hp).hierarchy
    0 ≤ difference T m.lattice v h t x ∧
    (1+t)^2 * difference T m.lattice v h t x ≤ (1+2*h)^2 * term T m.lattice v 0 0 1 x :=
  individualRate (m.refinement p hp).continuum hv hh ht x

#check matchedTransfer
#check matchedWitness
#print axioms matchedWitness
#print axioms matchedRate
#check matchedOptimum
#print axioms matchedTransfer
#print axioms matchedTail
#print axioms matchedDelay
#print axioms matchedOptimum
end SpectralTransfer

end
