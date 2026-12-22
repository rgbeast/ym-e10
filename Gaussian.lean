import Shift
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.TemperateGrowth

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
