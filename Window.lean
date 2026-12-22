import Tail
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
