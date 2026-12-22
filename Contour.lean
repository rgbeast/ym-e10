import Orbit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology Metric
open scoped Classical
namespace SpectralTransfer

/-- Cauchy's estimate turns local domination of holomorphic slices into a
    derivative bound. Only measurability in the variable of integration is needed. -/
theorem analyticIntegral {X : Type} [MeasurableSpace X] (μ : Measure X)
    {U : Set ℂ} (ho : IsOpen U) (F : ℂ → X → ℂ)
    (meas : ∀ z ∈ U, Measurable (F z))
    (hol : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (dom : ∀ z ∈ U, ∃ b : X → ℝ, Integrable b μ ∧
      ∀ᶠ w in 𝓝 z, ∀ x, ‖F w x‖ ≤ b x) :
    AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ ho
  intro z hz
  obtain ⟨b,hb,bb⟩ := dom z hz
  have hz' := ho.mem_nhds hz
  obtain ⟨R,hR,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem hz' bb)
  let r := R/3
  have hr : 0 < r := by unfold r; positivity
  let df (w : ℂ) (x : X) := deriv (fun a => F a x) w
  have incl (w : ℂ) (hw : w ∈ Metric.ball z r) :
      closedBall w r ⊆ U ∩ {a | ∀ x, ‖F a x‖ ≤ b x} := by
    intro y hy
    apply ball
    rw [mem_ball]
    rw [mem_ball] at hw
    rw [mem_closedBall] at hy
    unfold r at *
    linarith [dist_triangle y w z]
  have meas' : Measurable (df z) := by
    let f (w : ℂ) (x : X) := if w ∈ U then F w x else 0
    have fm (w) : Measurable (f w) := by
      unfold f
      by_cases hw : w ∈ U
      · simpa [hw] using meas w hw
      · simp [hw]
    apply measurable_of_tendsto_metrizable' (f := fun t : ℂ =>
      fun x => t⁻¹ * (f (z+t) x - F z x)) (𝓝[≠] 0)
    · intro t
      exact measurable_const.mul ((fm _).sub (meas z hz))
    rw [tendsto_pi_nhds]
    intro x
    have e := ((hol x).differentiableAt hz').hasDerivAt.tendsto_slope_zero
    apply e.congr'
    have lim : Tendsto (fun t : ℂ => z+t) (𝓝[≠] 0) (𝓝 z) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0:ℂ)}ᶜ) (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_add z
    filter_upwards [lim.eventually hz'] with y hy
    simp [f,show z+y ∈ U from hy]
  have bi : Integrable (F z) μ := hb.mono' (meas z hz).aestronglyMeasurable
    (Eventually.of_forall bb.self_of_nhds)
  have bound (x : X) (w) (hw : w ∈ Metric.ball z r) : ‖df w x‖ ≤ b x / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      apply (hol x).mono
      rw [closure_ball _ hr.ne']
      exact fun y h => (incl w hw h).1
    · exact fun y hy => (incl w hw (sphere_subset_closedBall hy)).2 x
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := df) (Metric.ball_mem_nhds z hr)
    (Eventually.mono (show ∀ᶠ w in 𝓝 z, w ∈ U from hz') fun a ha => (meas a ha).aestronglyMeasurable) bi meas'.aestronglyMeasurable
    (Eventually.of_forall bound) (hb.div_const r)
    (Eventually.of_forall fun x w hw =>
      ((hol x).differentiableAt (ho.mem_nhds ((incl w hw (mem_closedBall_self hr.le)).1))).hasDerivAt)
  exact der.2.differentiableAt.differentiableWithinAt
#print axioms analyticIntegral

def upper := {z : ℂ | 0 < z.im}
theorem upperOpen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
theorem upperConn : IsPreconnected upper := by
  have h : Convex ℝ upper := by
    intro x hx y hy a b ha hb e
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
    rcases ha.eq_or_lt with ha|ha
    · have : b = 1 := by linarith
      rw [← ha,this,zero_mul,one_mul,zero_add]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  exact h.isPreconnected

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {n : ℕ}

def lineSite (h : Fin n → ℝ) (z : ℂ) (p : Points n) : Hierarchy.ComplexTimes n :=
  fun j => time (p j) + z * (h j : ℂ)
def lineWave (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (z : ℂ) (p : Points n) :=
  S.wave n (lineSite h z p) (Hierarchy.spatialPoints p) l

theorem inside {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper)
    (p : Points n) : lineSite h z p ∈ Hierarchy.orderedTube n := by
  intro i j hij
  simp [lineSite]
  exact mul_lt_mul_of_pos_left (hh hij) hz

theorem lineCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper) :
    Continuous (lineWave S l h z) := by
  apply (S.continuous n l).comp_continuous
    (f := fun p : Points n => (lineSite h z p, Hierarchy.spatialPoints p))
  · unfold lineSite Hierarchy.spatialPoints spatial time
    fun_prop
  · exact fun p => ⟨inside hh hz p,Set.mem_univ _⟩

theorem lineHol (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) (p : Points n) :
    DifferentiableOn ℂ (fun z => lineWave S l h z p) upper := by
  apply (S.holomorphic n l (Hierarchy.spatialPoints p)).comp
    (f := fun z => lineSite h z p)
  · unfold lineSite; fun_prop
  · exact fun _ hz => inside hh hz p

def slide (h : Fin n → ℝ) (a : ℝ) : Points n :=
  WithLp.toLp 2 fun j => pureTime (a*h j)

theorem shifted (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (z : ℂ) (a : ℝ) (p : Points n) :
    lineWave S l h (z+a) p = lineWave S l h z (p + slide h a) := by
  have t : lineSite h (z+a) p = lineSite h z (p + slide h a) := by
    funext i
    simp [lineSite,time,slide,pureTime]
    ring
  have s : Hierarchy.spatialPoints p = Hierarchy.spatialPoints (p + slide h a) := by
    funext i
    ext j
    have ne : j.castSucc ≠ timeAxis := Fin.castSucc_ne_last j
    simp [Hierarchy.spatialPoints,spatial,slide,pureTime]
  unfold lineWave
  rw [t,s]

theorem onSlice (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (r : ℝ) (p : Points n) :
    lineWave S l h (r*Complex.I) p =
    S.wave n (Hierarchy.complexShift r h p) (Hierarchy.spatialPoints p) l := by
  unfold lineWave
  congr 2
  funext i
  simp [lineSite,Hierarchy.complexShift]
  ring

theorem lineBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : z ∈ upper) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in 𝓝 z, ∀ p, ‖lineWave S l h w p‖ ≤ B := by
  obtain ⟨m,K,hk,Hb⟩ := S.sliceGrowth n l
  have he : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Set.Ioc (0:ℝ) 1 ∧
      ∀ i j : Fin n, i < j → g ≤ z.im/2 * (h j-h i) := by
    apply Eventually.and
    · exact Ioc_mem_nhdsGT zero_lt_one
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i < j
    · have p : 0 < z.im/2 * (h j - h i) :=
        mul_pos (half_pos (show 0 < z.im from hz)) (sub_pos.mpr (hh hij))
      filter_upwards [Ioc_mem_nhdsGT p] with a ha
      exact fun _ => ha.2
    exact Eventually.of_forall fun _ hab => (hij hab).elim
  obtain ⟨g,hg,small⟩ := he.exists
  refine ⟨K*g⁻¹^m, mul_nonneg hk (pow_nonneg (inv_nonneg.mpr hg.1.le) _),?_⟩
  have pos : 0 < z.im := hz
  filter_upwards [Complex.continuous_im.continuousAt
    (lt_mem_nhds (show z.im/2 < z.im by linarith))] with w hw
  intro p
  have g' := Hb (fun i => w.im*h i) g hg (by
    intro i j hij
    change z.im/2 < w.im at hw
    exact (small i j hij).trans (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr (hh hij).le))) (p + slide h w.re)
  have s : (w.im:ℂ)*Complex.I + (w.re:ℂ) = w := by rw [add_comm,Complex.re_add_im]
  have e : Hierarchy.complexShift w.im h (p + slide h w.re) =
      Hierarchy.complexShift 1 (fun i => w.im*h i) (p + slide h w.re) := by
    funext i; simp [Hierarchy.complexShift]
  rw [← s,shifted,onSlice,e]
  exact g'
#print axioms lineBound
end SpectralTransfer
