import Contour

noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

/-- A test translated along the complex time line through h. Only the final
    translate is required to carry the Schwartz structure. -/
structure Sliding (h : Fin n → ℝ) (f : JointTest n) where
  g : ℂ → Points n → ℂ
  measurable : ∀ z, Measurable (g z)
  entire : ∀ p, Differentiable ℂ (fun z => g z p)
  localBound : ∀ z, ∃ b : Points n → ℝ, Integrable b ∧
    ∀ᶠ w in 𝓝 z, ∀ p, ‖g w p‖ ≤ b p
  realShift : ∀ (a : ℝ) p, g a (p + slide h a) = g 0 p
  finalShift : ∀ p, g Complex.I p = f p

variable {h : Fin n → ℝ} {f : JointTest n}
    (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : StrictMono h) (b : Sliding h f)

def convolution (z : ℂ) :=
  ∫ p, lineWave S l h z p * b.g 0 p

include hh in
theorem convHol : AnalyticOnNhd ℂ (convolution S l b) upper := by
  obtain ⟨g,hg,hg'⟩ := b.localBound 0
  apply analyticIntegral volume upperOpen (fun z p => lineWave S l h z p * b.g 0 p)
  · intro z hz
    exact (lineCont S l hh hz).measurable.mul (b.measurable _)
  · intro p
    exact (lineHol S l hh p).mul_const _
  · intro z hz
    obtain ⟨B,hB,bound⟩ := lineBound S l hh hz
    refine ⟨fun p => B*g p,hg.const_mul _,?_⟩
    filter_upwards [bound] with w hw
    intro p
    rw [norm_mul]
    exact mul_le_mul (hw p) (hg'.self_of_nhds p) (norm_nonneg _) hB

include hh in
theorem shiftedHol {a : ℂ} (ha : a ∈ upper) :
    AnalyticOnNhd ℂ (fun z => ∫ p, lineWave S l h a p * b.g (z-a) p) upper := by
  obtain ⟨B,hB,bound⟩ := lineBound S l hh ha
  apply analyticIntegral volume upperOpen (fun z p => lineWave S l h a p * b.g (z-a) p)
  · intro z _
    exact (lineCont S l hh ha).measurable.mul (b.measurable _)
  · intro p
    exact (((b.entire p).comp (differentiable_id.sub_const a)).const_mul _).differentiableOn
  · intro z _
    obtain ⟨g,hg,hg'⟩ := b.localBound (z-a)
    refine ⟨fun p => B*g p,hg.const_mul _,?_⟩
    have lim : Tendsto (fun w : ℂ => w-a) (𝓝 z) (𝓝 (z-a)) :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [lim.eventually hg'] with w hw
    intro p
    rw [norm_mul]
    exact mul_le_mul (bound.self_of_nhds p) (hw p) (norm_nonneg _) hB

include hh in
theorem convShift {a z : ℂ} (ha : a ∈ upper) (hz : z ∈ upper) :
    convolution S l b z = ∫ p, lineWave S l h a p * b.g (z-a) p := by
  apply (convHol S l hh b).eqOn_of_preconnected_of_frequently_eq
    (shiftedHol S l hh b ha) upperConn ha _ hz
  have lim : Tendsto (fun u : ℝ => a+u) (𝓝[≠] 0) (𝓝[≠] a) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0)).tendsto.const_add a
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  apply lim.frequently
  apply Frequently.of_forall
  intro u
  rw [add_sub_cancel_left,← integral_add_right_eq_self _ (slide h u)]
  unfold convolution
  apply integral_congr_ae
  filter_upwards with p
  rw [shifted,b.realShift]

include hh in
theorem fixedTestShift :
    S.surface n l f = ∫ p, lineWave S l h Complex.I p * b.g 0 p := by
  have hi : Complex.I ∈ upper := by simp [upper]
  have lim : Tendsto (fun r : ℝ => r*Complex.I + Complex.I)
      (𝓝[>] 0) (𝓝 Complex.I) := by
    simpa using ((Complex.continuous_ofReal.continuousWithinAt
        (s := Set.Ioi 0) (x := 0)).tendsto.mul_const Complex.I).add_const Complex.I
  have hlim := ((convHol S l hh b Complex.I hi).continuousAt.tendsto).comp lim
  apply tendsto_nhds_unique (S.boundary n l h hh f)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  have ha : (r:ℂ)*Complex.I ∈ upper := by simp [upper,pos]
  have hz : (r:ℂ)*Complex.I+Complex.I ∈ upper := by
    simp [upper];linarith
  change convolution S l b ((r:ℂ)*Complex.I+Complex.I) = _
  rw [convShift S l hh b ha hz,add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards with p
  rw [onSlice,b.finalShift]
#print axioms fixedTestShift
end SpectralTransfer
