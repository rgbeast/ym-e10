import Damping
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
