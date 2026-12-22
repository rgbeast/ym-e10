import Surface
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

theorem growthInt (f : JointTest n) (C : ℝ) (k : ℕ) :
    Integrable (fun y => ‖f y‖ * (C*(1+‖y‖)^k)) := by
  have h : Integrable (fun y => (1+‖y‖)^k * ‖f y‖) := by
    simp only [add_pow,one_pow,Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    simpa only [one_mul,mul_right_comm] using (f.integrable_pow_mul volume (k-i)).mul_const (k.choose i:ℝ)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h.const_mul C

theorem packOffset (p : Points n) : ‖pack 0 p‖ = ‖p‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [packNorm])

theorem shiftedContinuous {F : Points n → ℂ} (cf : Continuous F) {M : ℝ}
    (hm : ∀ p, ‖F p‖ ≤ M) (g : JointTest n) : Continuous (shiftedIntegral F g) := by
  have eq : shiftedIntegral F g = fun y => ∫ x, F (x+y) * g x := by
    funext y
    rw [shiftedIntegral,← integral_add_right_eq_self _ y]
    simp only [add_sub_cancel_right]
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_integral_filter_of_dominated_convergence (fun x => M*‖g x‖)
  · exact Eventually.of_forall fun _ => (by fun_prop)
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  · exact g.integrable.norm.const_mul _
  exact Eventually.of_forall fun x => by
    apply Continuous.tendsto
    fun_prop

theorem smoothLimit (S : PhaseSource T x H A) (l : Fin (n+n) → T.labels.carrier)
    {d : Fin (n+n) → ℝ} (hd : StrictMono d) (F : JointTest (n+n)) (g : JointTest n) :
    Tendsto (fun j => ∫ y, g y * shiftedIntegral (waveN S l d j) F (pack 0 y))
      atTop (𝓝 (∫ y, g y * S.surface _ l (offset F (pack 0 y)))) := by
  obtain ⟨k,M,_,bd⟩ := waveEnvelope S l hd F
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖ * (M*(1+‖y‖)^k))
  · apply Eventually.of_forall
    intro j
    obtain ⟨_,h⟩ := waveBd S l hd j
    exact (g.continuous.mul ((shiftedContinuous (waveCont S l hd j) h F).comp
      ((packCont n).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro j
    filter_upwards with y
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [packOffset] using bd j (pack 0 y)
  · exact growthInt g M k
  exact Eventually.of_forall fun y => (waveLim S l hd (offset F (pack 0 y))).const_mul _

theorem shiftFubini {F : Points (n+n) → ℂ} (cf : Continuous F) {M : ℝ}
    (hm : ∀ p, ‖F p‖ ≤ M) (G : JointTest (n+n)) (g : JointTest n) :
    (∫ y, g y * shiftedIntegral F G (pack 0 y)) =
      ∫ p, F p * (∫ y, g y * G (p - pack 0 y)) := by
  let u := fun y p => g y * (F p * G (p - pack 0 y))
  have a : Continuous (fun z : Points n × Points (n+n) => u z.1 z.2) := by
    have cp : Continuous fun y : Points n => pack 0 y := (packCont n).comp (continuous_const.prodMk continuous_id)
    unfold u; fun_prop
  have hi : Integrable (Function.uncurry u) (volume.prod volume) := by
    apply (integrable_prod_iff a.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun y => (shiftBound cf hm G (pack 0 y)).1.const_mul (g y)
    let b := fun y => ∫ p, ‖u y p‖
    have hb : AEStronglyMeasurable b :=
      (a.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    apply (g.integrable.norm.mul_const (M * ∫ x, ‖G x‖)).mono' hb
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [u,norm_mul,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [norm_mul] using (shiftBound cf hm G (pack 0 y)).2
  trans ∫ y, ∫ p, u y p
  · simp only [u,integral_const_mul,shiftedIntegral]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold u; ring

theorem tensorSwap (k f g : Fin n → TestFunction) (p : Points (n+n)) :
    (∫ y, Hierarchy.tensorTest f y * Hierarchy.tensorTest (twin conjugateTest k g) (p-pack 0 y)) =
    (∫ y, Hierarchy.tensorTest g y * Hierarchy.tensorTest (twin conjugateTest k f) (p-pack 0 y)) := by
  obtain ⟨v,rfl⟩ := (packed n).surjective p
  have eq : packed n v = pack v.fst v.snd := rfl
  letI : Measure.IsNegInvariant (volume : Measure (Points n)) :=
    ⟨(LinearIsometryEquiv.neg ℝ : Points n ≃ₗᵢ[ℝ] Points n).measurePreserving.map_eq⟩
  rw [eq,← integral_sub_left_eq_self _ (volume : Measure (Points n)) v.snd]
  apply integral_congr_ae
  filter_upwards with y
  rw [packDiff,packDiff,tensorPair,tensorPair,sub_sub_cancel]
  ring

theorem boundarySwap (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (k f g : Fin n → TestFunction) :
    (∫ y, Hierarchy.tensorTest f y * inner ℂ (physical A l k) (physical A l (displaced g y))) =
    (∫ y, Hierarchy.tensorTest g y * inner ℂ (physical A l k) (physical A l (displaced f y))) := by
  let L := twin A.adjointLabel l l
  have hd := twinStrict (heightGood n)
  obtain ⟨F,hf,_⟩ := S.tensor _ l f
  obtain ⟨G,hg,_⟩ := S.tensor _ l g
  obtain ⟨U,hu,_⟩ := S.tensor _ L (twin conjugateTest k g)
  obtain ⟨V,hv,_⟩ := S.tensor _ L (twin conjugateTest k f)
  have ek : displaced k 0 = k := by funext i; simp [displaced]
  have a := smoothLimit S L hd U F
  have b := smoothLimit S L hd V G
  unfold L at a b
  simp only [← displacedGram S l k g U hu,← displacedGram S l k f V hv,ek] at a b
  simp only [hf,hg] at a b
  have a0 := funext hf
  have b0 := funext hg
  apply tendsto_nhds_unique a
  apply b.congr'
  filter_upwards with j
  obtain ⟨_,hm⟩ := waveBd S L hd j
  rw [← a0,← b0,shiftFubini (waveCont S L hd j) hm V G,shiftFubini (waveCont S L hd j) hm U F]
  simp only [hf,hg,hu,hv,tensorSwap k g f]
#print axioms boundarySwap
end SpectralTransfer
