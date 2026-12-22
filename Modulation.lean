import SliceFit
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
