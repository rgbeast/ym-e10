import SmearSwap
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def fitVector (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) := regular A (chain T l p h) σ

def average (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) :=
  ∫ y : Points n, bell y • sharp A (chain T l (σ.val • y+p) h)

theorem chainState (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) : state A l h 1 p = sharp A (chain T l p h) := by
  unfold state row chain
  simp

theorem chainCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (hh : Good h) :
    Continuous (fun p => sharp A (chain T l p h)) := by
  simp_rw [← chainState]; exact stateCont S l hh zero_lt_one

theorem chainBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (hh : Good h) :
    ∃ M, 0 ≤ M ∧ ∀ p, ‖sharp A (chain T l p h)‖ ≤ M := by
  obtain ⟨M,bd⟩ := stateBound S l hh zero_lt_one
  refine ⟨M,(norm_nonneg _).trans (bd 0),?_⟩
  simpa only [chainState] using bd

theorem avgInt (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) (σ : Width) :
    Integrable (fun y : Points n => bell y • sharp A (chain T l (σ.val • y+p) h)) := by
  obtain ⟨M,_,bd⟩ := chainBound S l hh
  have cf : Continuous (fun y : Points n => sharp A (chain T l (σ.val • y+p) h)) :=
    (chainCont S l hh).comp (show Continuous (fun y : Points n => σ.val • y+p) by fun_prop)
  have meas : AEStronglyMeasurable
      (fun y : Points n => bell y • sharp A (chain T l (σ.val • y+p) h)) :=
    (bellIntegrable (n := n)).aestronglyMeasurable.smul cf.aestronglyMeasurable
  apply (bellIntegrable.norm.mul_const M).mono' meas
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)

theorem avgLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) :
    Tendsto (fun j => average A l h p (scaleN j)) atTop (𝓝 (sharp A (chain T l p h))) := by
  have e : (∫ y : Points n, bell y • sharp A (chain T l p h)) = sharp A (chain T l p h) := by
    rw [integral_smul_const,bellIntegral,one_smul]
  rw [← e]
  obtain ⟨M,_,bd⟩ := chainBound S l hh
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖bell y‖*M)
  · exact Eventually.of_forall fun j => (avgInt S l hh p (scaleN j)).aestronglyMeasurable
  · exact Eventually.of_forall fun j => Eventually.of_forall fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
  · exact bellIntegrable.norm.mul_const _
  filter_upwards with y
  have hy : Tendsto (fun j => (scaleN j).val • y+p) atTop (𝓝 p) := by
    simpa using (scaleLimit.smul_const y).add_const p
  exact tendsto_const_nhds.smul (((chainCont S l hh).tendsto p).comp hy)

theorem fitPhysical (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (p : Points n) (σ : Width) :
    fitVector A l h p σ = physical A l (fun i => site σ (p i) (h i) Complex.I) := by
  unfold fitVector regular chain physical
  rw [List.map_ofFn]
  rfl

theorem fitGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p q : Points n) (σ τ : Width) :
    inner ℂ (fitVector A l h p σ) (fitVector A l h q τ) =
      inner ℂ (average A l h p σ) (average A l h q τ) := by
  let d := twin Neg.neg h h
  let L := twin A.adjointLabel l l
  let f := fun i => site σ (p i) (h i) Complex.I
  let g := fun i => site τ (q i) (h i) Complex.I
  let w := twin id (fun _ : Fin n => σ) (fun _ => τ)
  have tests : twin conjugateTest f g =
      fun i => site (w i) (pack p q i) (d i) Complex.I := by
    funext i
    cases i using Fin.addCases <;> simp [w,d,f,g,turnSite]
  have hd : StrictMono d := twinStrict hh
  have hg : Integrable (fun u => lineWave S L d Complex.I (dilate w u + pack p q) * bell u) := by
    obtain ⟨B,_,hb⟩ := lineBound S L hd (show Complex.I ∈ upper by simp [upper])
    apply (bellIntegrable.norm.const_mul B).mono'
      (((lineCont S L hd (by simp [upper])).comp
        ((dilate w).continuous_of_finiteDimensional.add continuous_const)).aestronglyMeasurable.mul
        bellIntegrable.aestronglyMeasurable)
    filter_upwards with u
    change ‖lineWave S L d Complex.I (dilate w u + pack p q) * bell u‖ ≤ _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb.self_of_nhds _) (norm_nonneg _)
  rw [fitPhysical,fitPhysical,← vacuumTwin S l f g,tests,siteIntegral S L w _ hd,
    packIntegral _ hg,average,average,pairIntegral (H := H) (avgInt S l hh p σ) (avgInt S l hh q τ)]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  have eq : dilate w (pack a b) + pack p q = pack (σ.val • a+p) (τ.val • b+q) := by
    ext i
    cases i using Fin.addCases <;> simp [w,dilate_apply]
  have e : bell (pack a b) = conj (bell a) * bell b := by
    simp only [bell,← Complex.ofReal_pow,packNorm,Complex.ofReal_add,← Complex.exp_conj,
      map_mul,map_neg,Complex.conj_ofReal,← Complex.exp_add,mul_add]
  have pair := stateGram S l hh zero_lt_one (σ.val • a+p) (τ.val • b+q)
  simp only [chainState,one_mul,Complex.ofReal_one] at pair
  rw [inner_smul_left,inner_smul_right,eq,e]
  unfold L d
  rw [pair]
  ring

theorem fitAverage (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (p : Points n) (σ : Width) :
    fitVector A l h p σ = average A l h p σ := by
  let v := fitVector A l h p σ
  let w := average A l h p σ
  have eq (q) : inner ℂ (sharp A (chain T l q h)) v =
      inner ℂ (sharp A (chain T l q h)) w := by
    have hf := (sharpLimit S (chainAbove l q hh)).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
    have ha := (avgLimit S l hh q).inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))
    exact tendsto_nhds_unique hf (ha.congr' (Eventually.of_forall fun j =>
      (fitGram S l hh q p (scaleN j) σ).symm))
  have hv : inner ℂ w v = inner ℂ w w := by
    rw [← inner_conj_symm w v,← inner_conj_symm w w]
    apply congrArg (starRingEnd ℂ)
    change inner ℂ v (average A l h p σ) = inner ℂ w (average A l h p σ)
    rw [average,← integral_inner (avgInt S l hh p σ),← integral_inner (avgInt S l hh p σ)]
    apply integral_congr_ae
    filter_upwards with a
    rw [inner_smul_right,inner_smul_right,← inner_conj_symm v,← inner_conj_symm w,eq]
  have ev : inner ℂ v v = inner ℂ w w := fitGram S l hh p p σ σ
  have z : ‖w-v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),hv,← inner_self_eq_norm_sq (𝕜 := ℂ) v,ev,inner_self_eq_norm_sq]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
#print axioms fitAverage
end SpectralTransfer
