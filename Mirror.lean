module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/- Finite scalar identities. Input y j represents the reflected reading at s+j.
   n is R-2*s-2. The strip representation is a separate paper argument. -/
@[expose] public section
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
