import Individual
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


def agrees (A : WightmanTheory H T.labels) (B : WightmanTheory I T.labels)
    (u : H.carrier) (z : I.carrier) (v : List (Letter T)) :=
  inner ℂ u (sharp A v) = inner ℂ z (sharp B v)

theorem subSmall {f g : ℝ → ℂ} (hf : SmallJumps f) (hg : SmallJumps g) :
    SmallJumps (fun t => f t - g t) := by
  obtain ⟨r,C,hr,hc,le⟩ := hf
  obtain ⟨s,D,hs,hd,le'⟩ := hg
  refine ⟨min r s,C+D,lt_min hr hs,add_nonneg hc hd,?_⟩
  intro m hm d lim x
  have e (k : ℕ) (y) : jump d (fun t => f t - g t) k y = jump d f k y - jump d g k y := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [jumpSucc,ih,ih,jumpSucc,jumpSucc]; abel
  rw [e,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (le m hm d (le_min_iff.mp lim).1 x)
    (le' m hm d (le_min_iff.mp lim).2 x))

theorem moveAgreement (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T) {q : Letter T}
    (hv : above (v ++ q::w)) (d : Spacetime)
    (hl : ∀ᶠ t : ℝ in 𝓝 0, agrees A B u z (v ++ (q::w).map (move (t • d)))) :
    agrees A B u z (v ++ (q::w).map (move d)) := by
  have h := subSmall (movingSmall S (turnTwice S r ad) hv d (innerSL ℂ u))
    (movingSmall Z (turnTwice Z r ad) hv d (innerSL ℂ z))
  have e := propagate h (hl.mono (fun _ e => sub_eq_zero.mpr e)) 1
  simpa [agrees] using sub_eq_zero.mp e

theorem agreeLabels (S : PhaseSource T x H A) (Z : PhaseSource T y I B) {L : Set T.labels.carrier}
    (sp : Submodule.span ℂ L = ⊤)
    (init : ∀ p, admissible a b U p → inLab L p → agrees A B u z p)
    (hv : inLab L v) (h : admissible a b U (v ++ w)) :
    agrees A B u z (v ++ w) := by
  induction w generalizing v with
  | nil => exact init _ h (by simpa using hv)
  | cons q w ih =>
    let F := fun n => (innerSL ℂ u).toLinearMap.comp (inSlot A v w q (scaleN n)) -
      (innerSL ℂ z).toLinearMap.comp (inSlot B v w q (scaleN n))
    have eq (l) : agrees A B u z (v ++ relabel q l::w) ↔
        Tendsto (fun n => F n l) atTop (𝓝 0) := by
      have hv := (changeSlot h l).1
      have lim := ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (sharpLimit S hv)).sub
        ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) (sharpLimit Z hv))
      exact ⟨fun e => by rw [sub_eq_zero.mpr e] at lim; exact lim,
        fun e => sub_eq_zero.mp (tendsto_nhds_unique lim e)⟩
    apply (eq q.l).mpr
    have hm : q.l ∈ Submodule.span ℂ L := by rw [sp]; trivial
    generalize q.l = l at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      apply (eq y).mp
      have e : v ++ relabel q y::w = (v ++ [relabel q y]) ++ w := by simp
      have a' := changeSlot h y
      rw [e] at a' ⊢
      apply ih _ a'
      rw [inLab,List.forall_mem_append]
      exact ⟨hv,by simp [relabel,hy]⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add,add_zero] using hy.add hz
    | smul c y _ hy => simpa only [map_smul,smul_zero] using hy.const_smul c

theorem agreeSites (S : PhaseSource T x H A) (Z : PhaseSource T y I B) (ha : 0 ≤ a) (op : IsOpen U)
    (dense : Dense Y)
    (tested : ∀ w : Samples a b U Y K, agrees A B u z (pointsOf T (w.word ha)))
    (k : Fin n → K) {p : Fin n → Spacetime} (hp : Fits a b U p) :
    agrees A B u z (atSites T (fun i => WilsonData.physicalLabel T (k i).val) p) := by
  choose q hq hlim using fun i => mem_closure_iff_seq_limit.mp (dense (p i))
  let w := fun j i => q i j
  have he : Tendsto w atTop (𝓝 p) := tendsto_pi_nhds.mpr hlim
  let l := fun i => WilsonData.physicalLabel T (k i).val
  have h₁ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) ((sitesCont S l ha op hp).tendsto.comp he)
  have h₂ := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) ((sitesCont Z l ha op hp).tendsto.comp he)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [he.eventually (fitsOpen op hp)] with j hj
  let u : Samples a b U Y K := ⟨⟨n,fun i => (⟨w j i,hq i j⟩,k i)⟩,hj⟩
  have h := tested u
  rw [Samples.points] at h
  exact Eq.symm h

theorem agreeFlat (S : PhaseSource T x H A) (Z : PhaseSource T y I B)
    (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (tested : ∀ w : Samples a b U Y K, agrees A B u z (pointsOf T (w.word ha)))
    (h : above w) (hf : flat a b w) : agrees A B u z w := by
  apply releaseBy (agrees A B u z) (fun h d => moveAgreement S Z r ad h d)
    op hp zero _ (v := []) (w := w) (by simp [insideBox]) h hf
  intro l hl fl loc
  apply agreeLabels S Z sp (v := []) (w := l) _ (by simp [inLab]) ⟨hl,fl,loc⟩
  intro v hv hl
  let q := fun i => v.get i
  let y := fun i => place (q i).y (q i).h
  have mem (i) : q i ∈ v := List.get_mem _ _
  have ey (i) : eraseTime (y i) = (q i).y := by
    have e : eraseTime (place (q i).y (q i).h) = eraseTime (q i).y := by
      ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
    exact e.trans (eraseFlat (hv.2.1 _ (mem i)).1)
  have fit : Fits a b U y := by
    constructor
    · intro i; rw [placeTime]; exact (hv.2.1 _ (mem i)).2
    · intro i; rw [ey]; exact hv.2.2 _ (mem i)
    intro i j hij
    simpa only [y,placeTime] using
      (show (q i).h < (q j).h from List.pairwise_iff_get.mp hv.1.1 i j hij)
  choose k hk he using fun i => hl (q i) (mem i)
  have e := agreeSites S Z ha op dense tested (fun i => ⟨k i,hk i⟩) fit
  have key : atSites T (fun i => WilsonData.physicalLabel T (k i)) y = v := by
    unfold atSites
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    dsimp only [placeLetter]
    rw [he,ey,placeTime]
  rw [key] at e
  exact e

#print axioms agreeFlat
end SpectralTransfer
