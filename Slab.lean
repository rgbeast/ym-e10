import Lines
import Continuum
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {n : ℕ} {δ a b τ : ℝ} {h : Fin n → ℝ}

def inTimes (a b : ℝ) (v : PositiveWord C) :=
  ∀ p ∈ v.w.val, time p.1 ∈ Set.Ioo a b

abbrev SlabWord (C : WilsonFamily G) (a b : ℝ) :=
  {v : PositiveWord C // chronological v ∧ inTimes a b v}

def place (p : Spacetime) (s : ℝ) : Spacetime :=
  WithLp.toLp 2 fun i => if i = timeAxis then s else p i

@[simp] theorem placeTime (p : Spacetime) (s : ℝ) : time (place p s) = s := by
  simp [place,time]

theorem realize (recT : T.Reconstructed) (l : Fin n → T.labels.carrier)
    (p : Points n) (hh : Good h) (ht : ∀ i, h i ∈ Set.Ioo a b) :
    ∃ v : SlabWord C a b, pointsOf T v.val = chain T l (basePoints p) h := by
  have surj : Function.Surjective (WilsonData.physicalLabel T) :=
    recT.covers.comp recT.represents
  choose t ht' using fun i => surj (l i)
  let f := fun i => (place (p i) (h i),t i)
  have timeF (i) : time (f i).1 = h i := placeTime _ _
  have nd : ((List.ofFn f).map Prod.fst).Nodup := by
    rw [List.map_ofFn,List.nodup_iff_pairwise_ne,List.pairwise_ofFn]
    intro i j hij eq
    have he := congrArg time eq
    simp only [Function.comp_apply,timeF] at he
    exact (hh.mono hij).ne he
  let v : PositiveWord C := ⟨⟨List.ofFn f,nd⟩,by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact lt_of_lt_of_eq (hh.pos i) (timeF i).symm⟩
  have order : chronological v := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [timeF,timeF]; exact hh.mono hij
  have ins : inTimes a b v := by
    change ∀ p ∈ List.ofFn f, time p.1 ∈ Set.Ioo a b
    rw [List.forall_mem_ofFn_iff]
    intro i
    rw [timeF]; exact ht i
  refine ⟨⟨v,order,ins⟩,?_⟩
  change (List.ofFn f).map (encode T) = _
  rw [List.map_ofFn,chain]
  apply congrArg List.ofFn
  funext i
  have e : eraseTime (place (p i) (h i)) = eraseTime (p i) := by
    ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
  simp [encode,f,e,ht',basePoints]

theorem pickTimes (ha : 0 ≤ a) (hb : a < b) (n : ℕ) :
    ∃ g : Fin n → ℝ, Good g ∧ ∀ i, g i ∈ Set.Ioo a b := by
  let u := (b-a)/(n+1:ℝ)
  have hu : 0 < u := div_pos (sub_pos.mpr hb) (by positivity)
  have h₁ (i : Fin n) : a < a + height n i * u :=
    lt_add_of_pos_right _ (mul_pos ((heightGood n).pos i) hu)
  refine ⟨fun i => a + height n i * u,⟨fun i => ha.trans_lt (h₁ i),?_⟩,fun i => ⟨h₁ i,?_⟩⟩
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right ((heightGood n).mono hij) hu) _
  have e : (n+1:ℝ)*u = b-a := mul_div_cancel₀ _ (by positivity)
  have le : height n i < (n+1:ℝ) := by unfold height; exact_mod_cast Nat.add_lt_add_right i.isLt 1
  linarith [mul_lt_mul_of_pos_right le hu]

theorem widen (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier) (p : Points n)
    (ha : 0 ≤ a) (hb : a < b) (hh : Good h)
    (localGap : ∀ g, Good g → (∀ i, g i ∈ Set.Ioo a b) →
      annihilates A δ (chain T l p g)) :
    annihilates A δ (chain T l p h) := by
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
  have hlim := travelLine S l p hg d h1 (δ := δ) (by
    filter_upwards [ev,ev'] with t ht ht'
    exact localGap _ ht ht')
  simpa [eq,d] using hlim

theorem slabPhase (S : PhaseSource T x H A) (recT : T.Reconstructed)
    (ha : 0 ≤ a) (hb : a < b)
    (localGap : ∀ v : SlabWord C a b, annihilates A δ (pointsOf T v.val)) :
    SelectedPhaseDecayBound A δ := by
  apply bandWords S
  intro n l r hr p
  have good : Good (fun i => r * height n i) :=
    ⟨fun i => mul_pos hr ((heightGood n).pos i),
      fun _ _ hij => mul_lt_mul_of_pos_left ((heightGood n).mono hij) hr⟩
  apply realSites S l p good
  intro k hk
  apply widen S l _ ha hb hk
  intro g hg hi
  obtain ⟨v,e⟩ := realize recT l p hg hi
  rw [← e]
  exact localGap v

theorem slabTransfer (recT : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (ht : 0 < τ)
    (mix : MixedDecayBound T D (fun v : SlabWord C a b => v.val) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (fun v : SlabWord C a b => v.val) (fun v => v.property.1)
  let goal (Y : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Y.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply slabPhase (P.source T.selected) recT ha hb
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand recT L ht mix v T.selected)

theorem continuumSlab {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b) (ht : 0 < τ)
    (mix : MixedDecayBound T D (fun v : SlabWord C a b => v.val) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact slabTransfer c.reconstruction P c.adjoints ha hb ht mix
#print axioms continuumSlab
end SpectralTransfer
