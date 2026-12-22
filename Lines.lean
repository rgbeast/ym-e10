import Kernel
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 300000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {δ : ℝ} {h : Fin n → ℝ}

def pathZone (h d : Fin n → ℝ) : Set ℂ := {z | Good fun i => h i-z.re*d i}
theorem pathOpen (h d : Fin n → ℝ) : IsOpen (pathZone h d) := by
  have eq : pathZone h d =
      (⋂ i, {z : ℂ | 0 < h i-z.re*d i}) ∩
      (⋂ i, ⋂ j, {z : ℂ | i < j → h i-z.re*d i < h j-z.re*d j}) := by
    ext z
    simp only [pathZone,Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun a => ⟨a.pos,fun _ _ hij => a.mono hij⟩,fun a => ⟨a.1,fun i j => a.2 i j⟩⟩
  rw [eq]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite; intro i; exact isOpen_lt continuous_const (by fun_prop)
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases e : i < j
  · simp only [e,true_implies]; exact isOpen_lt (by fun_prop) (by fun_prop)
  simp [e]

theorem pathConnected (h d : Fin n → ℝ) : IsPreconnected (pathZone h d) := by
  have m {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
      (hx : 0 < x) (hy : 0 < y) : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      simpa [← h,he] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  have cv : Convex ℝ (pathZone h d) := by
    intro z hz w hw a b ha hb e
    have f (i) : h i - (a • z + b • w).re*d i =
        a*(h i-z.re*d i) + b*(h i-w.re*d i) := by
      rw [Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
      linear_combination -(h i)*e
    constructor
    · intro i; rw [f]; exact m ha hb e (hz.pos i) (hw.pos i)
    intro i j hij
    dsimp only
    rw [f,f,← sub_pos]
    linarith only [m ha hb e (sub_pos.mpr (hz.mono hij)) (sub_pos.mpr (hw.mono hij))]
  exact cv.isPreconnected

def chain (T : Hierarchy C) (l : Fin n → T.labels.carrier) (p : Points n)
    (h : Fin n → ℝ) := List.ofFn fun i => (⟨l i,p i,h i⟩ : Letter T)

theorem chainAbove (l : Fin n → T.labels.carrier) (p : Points n) (hh : Good h) :
    above (chain T l p h) := by
  constructor
  · rw [ordered,chain,List.pairwise_ofFn]; exact hh.mono
  rw [chain,List.forall_mem_ofFn_iff]; exact hh.pos

def travel (p : Points n) (d : Fin n → ℝ) (z : ℂ) : Points n :=
  WithLp.toLp 2 fun i => p i + pureTime (z.im*d i)

theorem travelLine (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (d : Fin n → ℝ) {z : ℂ} (hz : z ∈ pathZone h d)
    (hs : ∀ᶠ a : ℝ in 𝓝 0, annihilates A δ (chain T l p (fun i => h i-a*d i))) :
    annihilates A δ (chain T l (travel p d z) (fun i => h i-z.re*d i)) := by
  let s : Letter T → ℝ := fun a => Function.extend h d (fun _ => 0) a.h
  let v := chain T l p h
  have eq (u : ℂ) : v.map (along s u) =
      chain T l (travel p d u) (fun i => h i-u.re*d i) := by
    unfold v chain
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [along,s,hh.mono.injective.extend_apply,travel]
  have hv (u) (hu : u ∈ pathZone h d) : above (v.map (along s u)) := by
    rw [eq]
    exact chainAbove l _ hu
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  let J := A.energyMomentum.projection (band δ)
  unfold annihilates
  rw [← eq z]
  apply ext_inner_left ℂ
  intro w
  have ai := curveAnalytic S v s (pathOpen h d) hv (ContinuousLinearMap.adjoint J w)
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa using ha
  have he : Set.EqOn
      (fun u => inner ℂ (ContinuousLinearMap.adjoint J w) (sharp A (v.map (along s u))))
      (fun _ => (0:ℂ)) (pathZone h d) := by
    apply ai.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const (pathConnected h d) h0
    apply lim.frequently
    apply Eventually.frequently
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with a ha
    have ep : travel p d a = p := by ext i; simp [travel,pureTime]
    rw [ContinuousLinearMap.adjoint_inner_left,eq,ep,Complex.ofReal_re]
    change inner ℂ w (J _) = 0
    rw [show J (sharp A (chain T l p (fun i => h i-a*d i))) = 0 from ha,inner_zero_right]
  rw [inner_zero_right]
  exact (ContinuousLinearMap.adjoint_inner_left J _ w).symm.trans (he hz)

def basePoints (p : Points n) : Points n := WithLp.toLp 2 (fun i => eraseTime (p i))

theorem realSites (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h)
    (hs : ∀ g, Good g → annihilates A δ (chain T l (basePoints p) g)) :
    annihilates A δ (chain T l p h) := by
  let d := fun i => time (p i)
  have hm : Complex.I ∈ pathZone h d := by simpa [pathZone] using hh
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  have ev : ∀ᶠ a : ℝ in 𝓝 0, (a:ℂ) ∈ pathZone h d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen h d).mem_nhds (by simpa using h0))
  have he : travel (basePoints p) d Complex.I = p := by
    ext i j
    by_cases e : j = timeAxis <;> simp [travel,basePoints,d,time,eraseTime,pureTime,e]
  have a := travelLine S l (basePoints p) hh d hm (δ := δ) (by
    filter_upwards [ev] with a ha
    exact hs _ ha)
  simpa [he] using a
#print axioms realSites
end SpectralTransfer
