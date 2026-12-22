import Propagation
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
