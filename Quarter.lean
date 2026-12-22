module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/- Three-time estimates on the realification of the mixed Hilbert space. -/
@[expose] public section
noncomputable section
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
