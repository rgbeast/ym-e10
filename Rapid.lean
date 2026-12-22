import Distinguish
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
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
