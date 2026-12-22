import Offset
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

def displaced (f : Fin n → TestFunction) (p : Points n) := fun i => offset (f i) (p i)

theorem tensorOffset (f : Fin n → TestFunction) (p q : Points n) :
    Hierarchy.tensorTest (displaced f p) q = Hierarchy.tensorTest f (q-p) := rfl

theorem packDiff (x y p q : Points n) : pack x y - pack p q = pack (x-p) (y-q) := by
  ext i
  cases i using Fin.addCases <;> simp

theorem packNorm (x y : Points n) : ‖pack x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have e := (packed n).norm_map (WithLp.toLp 2 (x,y))
  change ‖pack x y‖ = _ at e
  rw [e,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem displacedGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f g : Fin n → TestFunction) (F : JointTest (n+n))
    (hf : ∀ q, F q = Hierarchy.tensorTest (twin conjugateTest f g) q) (p q : Points n) :
    inner ℂ (physical A l (displaced f p)) (physical A l (displaced g q)) =
      S.surface _ (twin A.adjointLabel l l) (offset F (pack p q)) := by
  obtain ⟨G,hg,eg⟩ := S.tensor _ (twin A.adjointLabel l l)
    (twin conjugateTest (displaced f p) (displaced g q))
  rw [← vacuumTwin S,← eg]
  have e : G = offset F (pack p q) := by
    ext1 w
    obtain ⟨v,rfl⟩ := (packed n).surjective w
    change G (pack v.fst v.snd) = offset F (pack p q) (pack v.fst v.snd)
    rw [hg,tensorPair,offsetApply,packDiff,hf,tensorPair,tensorOffset,tensorOffset]
  rw [e]

theorem displacedCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) : Continuous (fun p => physical A l (displaced f p)) := by
  obtain ⟨F,hf,_⟩ := S.tensor _ (twin A.adjointLabel l l) (twin conjugateTest f f)
  have h := (S.surface _ (twin A.adjointLabel l l)).continuous.comp ((offsetCont F).comp (packCont n))
  apply continuous_iff_continuousAt.mpr
  intro p
  apply gramTendsto (H := H)
  · simp only [displacedGram S l f f F hf]
    exact (h.comp (continuous_id.prodMk continuous_id)).continuousAt
  simp only [displacedGram S l f f F hf]
  exact (h.comp (continuous_const.prodMk continuous_id)).continuousAt

def waveN (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (j : ℕ) := lineWave S l h ((scaleN j).val*Complex.I)

theorem waveCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (j : ℕ) : Continuous (waveN S l h j) :=
  lineCont S l hh (by simp [upper,(scaleN j).property])

theorem waveBd (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (j : ℕ) : ∃ M, ∀ p, ‖waveN S l h j p‖ ≤ M := by
  obtain ⟨B,_,hb⟩ := lineBound S l hh
    (show ((scaleN j).val:ℂ)*Complex.I ∈ upper by simp [upper,(scaleN j).property])
  exact ⟨B,hb.self_of_nhds⟩

theorem waveLim (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (F : JointTest n) :
    Tendsto (fun j => ∫ p, waveN S l h j p * F p) atTop (𝓝 (S.surface n l F)) := by
  have hlim : Tendsto (fun j => (scaleN j).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scaleLimit,Eventually.of_forall fun j => (scaleN j).property⟩
  simpa only [waveN,onSlice,Function.comp_def] using (S.boundary _ l h hh F).comp hlim

theorem waveEnvelope (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (F : JointTest n) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ j y,
      ‖shiftedIntegral (waveN S l h j) F y‖ ≤ M * (1+‖y‖)^k := by
  apply shiftEnvelope (waveCont S l hh) (waveBd S l hh) _ F
  intro g
  simpa only [bddAbove_def,Set.forall_mem_range] using (waveLim S l hh g).norm.bddAbove_range

theorem displacementBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖physical A l (displaced f y)‖ ≤ M*(1+‖y‖)^k := by
  let L := twin A.adjointLabel l l
  obtain ⟨F,hf,_⟩ := S.tensor _ L (twin conjugateTest f f)
  obtain ⟨k,M,hm,bd⟩ := waveEnvelope S L (twinStrict (heightGood n)) F
  refine ⟨k,1+M*2^k,by positivity,fun y => ?_⟩
  have e : ‖physical A l (displaced f y)‖^2 ≤ M*(1+‖pack y y‖)^k := by
    rw [← show ‖inner ℂ (physical A l (displaced f y)) (physical A l (displaced f y))‖ =
        ‖physical A l (displaced f y)‖^2 by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)],
        displacedGram S l f f F hf]
    exact le_of_tendsto (waveLim S L (twinStrict (heightGood n)) (offset F (pack y y))).norm
      (Eventually.of_forall fun j => bd j (pack y y))
  have le : 1+‖pack y y‖ ≤ 2*(1+‖y‖) := by nlinarith [packNorm y y,norm_nonneg y]
  have big : (1:ℝ) ≤ (1+‖y‖)^k := one_le_pow₀ (by simp)
  rw [add_mul,one_mul,mul_assoc,← mul_pow]
  nlinarith [e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le k) hm)]
#print axioms displacementBound
end SpectralTransfer
