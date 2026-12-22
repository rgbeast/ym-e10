import Exchange
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def folded (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (y : Points n) :=
  Hierarchy.tensorTest f y • physical A l (displaced g y)

theorem foldInt (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) : Integrable (folded A l f g) := by
  obtain ⟨F,hf,_⟩ := S.tensor _ l f
  obtain ⟨k,M,_,bd⟩ := displacementBound S l g
  unfold folded
  rw [← show ⇑F = Hierarchy.tensorTest f from funext hf]
  apply (growthInt F M k).mono' (F.continuous.smul (displacedCont S l g)).aestronglyMeasurable
  filter_upwards with y
  change ‖F y • physical A l (displaced g y)‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

theorem foldSwap (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) :
    (∫ y, folded A l f g y) = ∫ y, folded A l g f y := by
  let w := (∫ y, folded A l f g y) - ∫ y, folded A l g f y
  have h (k) : inner ℂ (physical A l k) w = 0 := by
    unfold w
    rw [inner_sub_right,← integral_inner (foldInt S l f g),
      ← integral_inner (foldInt S l g f)]
    simp only [folded,inner_smul_right]
    exact sub_eq_zero.mpr (boundarySwap S l k f g)
  have e (f' g') : inner ℂ w (∫ y, folded A l f' g' y) = 0 := by
    rw [← integral_inner (foldInt S l f' g')]
    have he (y) : inner ℂ w (folded A l f' g' y) = 0 := by
      rw [folded,inner_smul_right,← inner_conj_symm,h,map_zero,mul_zero]
    simp only [he,integral_zero]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (inner_sub_right w _ _).trans (by rw [e,e,sub_zero])

def realPacket (r : Width) (p : Points n) := fun i => site r (p i) 0 0

theorem packetShift (r : Width) (p : Points n) :
    displaced (realPacket r 0) p = realPacket r p := by
  funext i
  ext1 x
  change ((r.val:ℂ)^4)⁻¹ * Complex.exp (gaussianPhase (rate r) 0 (pureTime 0) 0 (x-p i)) =
    ((r.val:ℂ)^4)⁻¹ * Complex.exp (gaussianPhase (rate r) (p i) (pureTime 0) 0 x)
  simp [gaussianPhase]

theorem bellMoment (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (C : ℝ) (k : ℕ) :
    Integrable (fun y : Points n => ‖bell y‖ * (C*(1+‖y‖)^k)) := by
  obtain ⟨F,hF,_⟩ := S.tensor _ l (realPacket ⟨1,zero_lt_one⟩ 0)
  let r := fun _ : Fin n => (⟨1,zero_lt_one⟩ : Width)
  have e (y : Points n) : F y = bell y := by
    have m : dilate r y = y := by ext i; simp [dilate_apply,r]
    have a := weightValue r 0 (fun _ => 0) y
    rw [m,add_zero,det_dilate] at a
    rw [hF]
    simpa [r,weights,Hierarchy.tensorTest,realPacket] using a
  simpa only [e] using growthInt F C k

theorem gaussApprox (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (u : H.carrier)
    (ev : ∀ r (p : Points n), inner ℂ u (physical A l (realPacket r p)) = 0) :
    inner ℂ u (physical A l f) = 0 := by
  let F := fun p => inner ℂ u (physical A l (displaced f p))
  have co : Continuous F := continuous_const.inner (𝕜 := ℂ) (displacedCont S l f)
  have e (r : Width) : (∫ p : Points n, F (r.val • p) * bell p) = 0 := by
    have eq := congrArg (fun v => inner ℂ u v) (foldSwap S l (realPacket r 0) f)
    rw [← integral_inner (foldInt S l _ _),← integral_inner (foldInt S l _ _)] at eq
    simp only [folded,inner_smul_right,packetShift,ev,mul_zero,integral_zero] at eq
    have a := changeWidths (fun _ => r) 0 (fun _ => 0) F co
    have es (p : Points n) : dilate (fun _ => r) p = r.val • p := by ext i; simp [dilate_apply]
    simp only [es,add_zero] at a
    rw [← a]
    simpa only [F,mul_comm,weights,realPacket,Hierarchy.tensorTest] using eq
  obtain ⟨k,M,hm,bd⟩ := displacementBound S l f
  have hl : Tendsto (fun j => ∫ p : Points n, F ((scaleN j).val • p) * bell p) atTop
      (𝓝 (∫ p : Points n, F 0 * bell p)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p => ‖bell p‖ * (‖u‖*M*(1+‖p‖)^k))
    · apply Eventually.of_forall
      intro j
      have hj : Continuous (fun p : Points n => F ((scaleN j).val • p)) := by fun_prop
      exact
        hj.aestronglyMeasurable.mul
          (bellIntegrable (n := n)).aestronglyMeasurable
    · filter_upwards [scaleLimit.eventually (gt_mem_nhds zero_lt_one)] with j hj
      filter_upwards with p
      rw [norm_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have le : ‖(scaleN j).val • p‖ ≤ ‖p‖ := by
        rw [norm_smul,Real.norm_of_nonneg (scaleN j).property.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hj.le
      apply le_trans (norm_inner_le_norm _ _)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (bd _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) _) hm)
    · exact bellMoment S l _ _
    filter_upwards with p
    have lim : Tendsto (fun j => (scaleN j).val • p) atTop (𝓝 0) := by simpa using scaleLimit.smul_const p
    exact ((co.tendsto 0).comp lim).mul_const _
  rw [integral_const_mul,bellIntegral,mul_one] at hl
  have z := tendsto_nhds_unique hl ((tendsto_const_nhds (x := (0:ℂ))).congr'
    (Eventually.of_forall fun j => (e (scaleN j)).symm))
  have e0 : displaced f 0 = f := by funext i; simp [displaced]
  simpa only [F,e0] using z
#print axioms gaussApprox
end SpectralTransfer
