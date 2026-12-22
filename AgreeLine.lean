import Agreement
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x y : T.Character} {H I : HilbertSpace} {A : WightmanTheory H T.labels}
    {B : WightmanTheory I T.labels} {u : H.carrier} {z : I.carrier}
    {v w : List (Letter T)} {a b : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C} {n : ℕ} {h : Fin n → ℝ}

theorem agreeLine (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (d : Fin n → ℝ) {ζ : ℂ} (hz : ζ ∈ pathZone h d)
    (hs : ∀ᶠ a : ℝ in 𝓝 0, agrees A B u z (chain T l p (fun i => h i-a*d i))) :
    agrees A B u z (chain T l (travel p d ζ) (fun i => h i-ζ.re*d i)) := by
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
  unfold agrees
  rw [← eq ζ]
  have ai := curveAnalytic S v s (pathOpen h d) hv u
  have bi := curveAnalytic Z v s (pathOpen h d) hv z
  have lim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Complex.continuous_ofReal.continuousWithinAt
        (s := {0}ᶜ) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa using ha
  have cmp : Set.EqOn
      (fun r => inner ℂ u (sharp A (v.map (along s r))))
      (fun r => inner ℂ z (sharp B (v.map (along s r)))) (pathZone h d) := by
    apply ai.eqOn_of_preconnected_of_frequently_eq bi (pathConnected h d) h0
    apply lim.frequently
    apply Eventually.frequently
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with a ha
    have ep : travel p d a = p := by ext i; simp [travel,pureTime]
    rw [eq,ep,Complex.ofReal_re]
    exact ha
  exact cmp hz

theorem agreeHeights (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier) (p : Points n)
    (ha : 0 ≤ a) (hb : a < b) (hh : Good h)
    (localGap : ∀ g, Good g → (∀ i, g i ∈ Set.Ioo a b) →
      agrees A B u z (chain T l p g)) :
    agrees A B u z (chain T l p h) := by
  obtain ⟨g,hg,hin⟩ := pickTimes ha hb n
  let d := fun i => g i - h i
  have h1 : (1:ℂ) ∈ pathZone g d := by simpa [pathZone,d] using hh
  have h0 : (0:ℂ) ∈ pathZone g d := by simpa [pathZone] using hg
  have ev : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ pathZone g d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen g d).mem_nhds (by simpa using h0))
  have ev' : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, g i-t*d i ∈ Set.Ioo a b := by
    rw [eventually_all]
    intro i
    exact (show Continuous fun t : ℝ => g i-t*d i by fun_prop).continuousAt
      (isOpen_Ioo.mem_nhds (by simpa using hin i))
  have eq : travel p d 1 = p := by ext i; simp [travel,pureTime]
  have hlim := agreeLine S Z l p hg d h1 (u := u) (z := z) (by
    filter_upwards [ev,ev'] with t ht ht'
    exact localGap _ ht ht')
  simpa [eq,d] using hlim

theorem agreeReal (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h)
    (hs : ∀ g, Good g → agrees A B u z (chain T l (basePoints p) g)) :
    agrees A B u z (chain T l p h) := by
  let d := fun i => time (p i)
  have hm : Complex.I ∈ pathZone h d := by simpa [pathZone] using hh
  have h0 : (0:ℂ) ∈ pathZone h d := by simpa [pathZone] using hh
  have ev : ∀ᶠ a : ℝ in 𝓝 0, (a:ℂ) ∈ pathZone h d :=
    Complex.continuous_ofReal.continuousAt ((pathOpen h d).mem_nhds (by simpa using h0))
  have he : travel (basePoints p) d Complex.I = p := by
    ext i j
    by_cases e : j = timeAxis <;> simp [travel,basePoints,d,time,eraseTime,pureTime,e]
  have a := agreeLine S Z l (basePoints p) hh d hm (u := u) (z := z) (by
    filter_upwards [ev] with a ha
    exact hs _ ha)
  simpa [he] using a
theorem agreeChains (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (tested : ∀ w : Samples a b U rationalSites (basisTokens r),
      agrees A B u z (pointsOf T (w.word ha)))
    (l : Fin n → T.labels.carrier) (q : Points n) (hh : Good h) :
    agrees A B u z (chain T l q h) := by
  apply agreeReal S Z l q hh
  intro g hg
  apply agreeHeights S Z l _ ha hb hg
  intro k hk valid
  apply agreeFlat S Z r ad ha op hp zero rationalDense (tokenSpan r) tested (chainAbove _ _ hk)
  intro j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
  exact ⟨by simp [basePoints,time,eraseTime],valid i⟩
#print axioms agreeChains
end SpectralTransfer
