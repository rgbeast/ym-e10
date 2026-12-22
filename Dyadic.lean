module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- A scalar transfer lemma for time differences on compact phase spaces. -/
public section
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
