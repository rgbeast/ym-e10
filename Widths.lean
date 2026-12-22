import Smearing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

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
