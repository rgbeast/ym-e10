import Packets
noncomputable section
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases Filter Topology
open scoped ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 200000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {a b h t δ : ℝ}
    {U : Set Spacetime} {K : Set C.Token} {J : Type} [Fintype J]

theorem shiftRational {x : Spacetime} (hx : x ∈ rationalSites) (s : ℚ) :
    advance s x ∈ rationalSites := by
  obtain ⟨q,rfl⟩ := hx
  refine ⟨fun i => q i + if i = timeAxis then s else 0,?_⟩
  ext i
  by_cases hi : i = timeAxis <;> simp [advance,hi]

theorem advanceWindow (u : Samples a b U rationalSites K) :
    ∃ d : ℚ, 0 < (d:ℝ) ∧ ∀ s : ℚ, 0 ≤ (s:ℝ) → (s:ℝ) ≤ (d:ℝ) →
      ∃ w : Samples a b U rationalSites K, ∀ ha : 0 ≤ a, (w.word ha).w.val = later s (u.word ha) := by
  have he : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ i, time (u.sites i) + z < b := by
    rw [eventually_all]
    intro i
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (u.property.times i).2)).filter_mono nhdsWithin_le_nhds] with z hz
    exact (lt_sub_iff_add_lt'.mp hz)
  obtain ⟨e,he,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨d,hd,hde⟩ := exists_rat_btwn (show 0 < e from he)
  refine ⟨d,hd,fun s hs hs' => ?_⟩
  let q := fun i => advance s (u.sites i)
  have eq (i) : time (q i) = time (u.sites i) + s := by simp [q,advance,time]
  have hf : Fits a b U q := by
    constructor
    · intro i
      rw [eq]
      exact ⟨lt_of_lt_of_le (u.property.times i).1 (le_add_of_nonneg_right hs),
        lt_of_le_of_lt (add_le_add_right hs' _) (sub (show (d:ℝ) ∈ Set.Ioo 0 e from ⟨hd,hde⟩) i)⟩
    · intro i
      have key : eraseTime (q i) = eraseTime (u.sites i) := by
        ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,q,advance,hj]
      rw [key]; exact u.property.space i
    intro i j hij
    simp only [eq]
    exact add_lt_add_left (u.property.mono hij) _
  let w : Samples a b U rationalSites K :=
    ⟨⟨u.val.1,fun i => (⟨q i,shiftRational (u.val.2 i).1.property s⟩,(u.val.2 i).2)⟩,hf⟩
  refine ⟨w,fun ha => ?_⟩
  unfold later Samples.word
  rw [List.map_ofFn]
  rfl

theorem laterCompose {u v : PositiveWord C} {s : ℝ} (eq : v.w.val = later s u) (t : ℝ) :
    later t v = later (t+s) u := by
  unfold later
  rw [eq,later,List.map_map]
  apply List.map_congr_left
  intro p _
  change (advance t (advance s p.1),p.2) = _
  have e : advance t (advance s p.1) = advance (t+s) p.1 := by
    ext i
    by_cases hi : i = timeAxis <;> simp [advance,hi,add_assoc,add_comm s t]
  rw [e]

theorem entryShift {u v w : PositiveWord C} {s r : ℝ}
    (e : v.w.val = later s u) (f : w.w.val = later r u)
    (z : ℝ) (h t : ℝ) :
    entry T D v w h t (z:ℂ) none = z * crossed T D u h s (t+r) := by
  unfold entry crossTerm crossWord crossed term pairWord
  simp only [laterCompose e,laterCompose f,zero_add,add_comm h s,
    show t+h+r = t+r+h by ring,neg_mul,one_mul,Complex.neg_re,Complex.re_ofReal_mul]
  ring

def TableBound (T : Hierarchy C) (D : WilsonData R C) {ι : Type}
    (A : ι → PositiveWord C) (h t B : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (u : J → ι) (c : J → ℂ),
    quadratic T D (A ∘ u) c h t none ≤ B * quadratic T D (A ∘ u) c h 0 none

theorem tableLocal {ha : 0 ≤ a}
    (bound : TableBound T D (catalogue ha b U rationalSites K) h t (Real.exp (-δ*t))) :
    LocalBound T D (catalogue ha b U rationalSites K) h t δ := by
  intro u
  obtain ⟨d,hd,shift⟩ := advanceWindow u
  refine ⟨d,hd,?_⟩
  intro k J inst c s hs
  let q : J → ℚ := fun j => s j * (d/2^k)
  have cast (j) : (q j:ℝ) = (s j:ℝ) * (d/2^k) := by simp [q]
  have hp (j) : 0 ≤ (q j:ℝ) := by rw [cast]; positivity
  have ub (j) : (q j:ℝ) ≤ d := by
    rw [cast]
    calc
      _ ≤ (2:ℝ)^k * (d/2^k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  choose w ew using fun j => shift (q j) (hp j) (ub j)
  have eq (z : ℝ) :
      quadratic T D (catalogue ha b U rationalSites K ∘ w) (fun i => (c i:ℂ)) h z none =
        localForm T D (u.word ha) h c (fun j => (s j:ℝ)*(d/2^k)) z := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [catalogue,Function.comp_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
      entryShift (ew i ha) (ew j ha),cast]
  have result := bound J w (fun i => (c i:ℂ))
  rw [eq,eq] at result
  exact result
#print axioms tableLocal
end SpectralTransfer
