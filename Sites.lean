import Letters
noncomputable section
open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 70000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {a b : ℝ} {U : Set Spacetime} {p q : Fin n → Spacetime}

def placeLetter (T : Hierarchy C) (l : Fin n → T.labels.carrier)
    (p : Fin n → Spacetime) (i : Fin n) : Letter T :=
  ⟨l i,eraseTime (p i),time (p i)⟩

def atSites (T : Hierarchy C) (l : Fin n → T.labels.carrier) (p : Fin n → Spacetime) :=
  List.ofFn (placeLetter T l p)

structure Fits (a b : ℝ) (U : Set Spacetime) (p : Fin n → Spacetime) : Prop where
  times : ∀ i, time (p i) ∈ Set.Ioo a b
  space : ∀ i, eraseTime (p i) ∈ U
  mono : StrictMono (fun i => time (p i))

theorem eraseCont : Continuous eraseTime := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  by_cases h : i = timeAxis <;> simp [h] <;> fun_prop

theorem fitsOpen (op : IsOpen U) (h : Fits a b U p) : ∀ᶠ q in 𝓝 p, Fits a b U q := by
  have t (i : Fin n) : Continuous (fun q : Fin n → Spacetime => time (q i)) :=
    timeCont.comp (continuous_apply i)
  have ht : ∀ᶠ q in 𝓝 p, ∀ i, time (q i) ∈ Set.Ioo a b := by
    rw [eventually_all]
    exact fun i => (t i).continuousAt (isOpen_Ioo.mem_nhds (h.times i))
  have hs : ∀ᶠ q in 𝓝 p, ∀ i, eraseTime (q i) ∈ U := by
    rw [eventually_all]
    exact fun i => (eraseCont.comp (continuous_apply i)).continuousAt (op.mem_nhds (h.space i))
  have hm : ∀ᶠ q in 𝓝 p, ∀ i j, i < j → time (q i) < time (q j) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : i < j
    · filter_upwards [(isOpen_lt (t i) (t j)).mem_nhds (h.mono e)] with q hq using fun _ => hq
    simp [e]
  filter_upwards [ht,hs,hm] with q qt qs qm using ⟨qt,qs,fun i j => qm i j⟩

theorem sitesAbove (l : Fin n → T.labels.carrier) (ha : 0 ≤ a) (h : Fits a b U p) :
    above (atSites T l p) := by
  constructor
  · rw [ordered,atSites,List.pairwise_ofFn]
    exact h.mono
  rw [atSites,List.forall_mem_ofFn_iff]
  exact fun i => ha.trans_lt (h.times i).1

def pairTime (p q : Fin n → Spacetime) :=
  fun i => (time (twin flipTime p q i) : ℂ) * Complex.I

def pairSpace (p q : Fin n → Spacetime) :=
  fun i => spatial (twin flipTime p q i)

theorem timeOrder (ha : 0 ≤ a) (hp : Fits a b U p) (hq : Fits a b U q) :
    pairTime p q ∈ Hierarchy.orderedTube (n+n) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [pairTime,twinLeft,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    have e (y) : time (flipTime y) = -time y := by simp [time,flipTime]
    rw [e,e,neg_lt_neg_iff]
    apply hp.mono
    simp only [Fin.lt_def,Fin.val_rev,Fin.val_castAdd] at *
    omega
  · simp only [pairTime,twinLeft,twinRight,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    rw [show ∀ y, time (flipTime y) = -time y by intro y; simp [time,flipTime]]
    exact lt_trans (neg_neg_of_pos (ha.trans_lt (hp.times _).1)) (ha.trans_lt (hq.times _).1)
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hij
    omega
  · simp only [pairTime,twinRight,Complex.mul_im,Complex.I_im,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
    apply hq.mono
    simpa using hij

theorem siteGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (ha : 0 ≤ a) (hp : Fits a b U p) (hq : Fits a b U q) :
    inner ℂ (sharp A (atSites T l p)) (sharp A (atSites T l q)) =
    S.wave (n+n) (pairTime p q) (pairSpace p q) (twin A.adjointLabel l l) := by
  rw [sharpGram S (sitesAbove l ha hp) (sitesAbove l ha hq),gramList,atSites,atSites,
    ← twinList,valueOfFn]
  let u := twin (turn A) (placeLetter T l p) (placeLetter T l q)
  have et : (fun i => stamp (u i)) = pairTime p q := by
    funext i
    cases i using Fin.addCases <;>
      simp [stamp,u,pairTime,turn,placeLetter,time,flipTime,eraseTime,mul_comm]
  have es : (fun i => spatial (u i).y) = pairSpace p q := by
    funext i
    ext j
    cases i using Fin.addCases <;>
      simp [u,pairSpace,turn,placeLetter,spatial,flipTime,eraseTime]
  have el : (fun i => (u i).l) = twin A.adjointLabel l l := by
    funext i
    cases i using Fin.addCases <;> simp [u,placeLetter,turn]
  rw [et,es,el]

theorem pairContinuous (n : ℕ) : Continuous (fun u : (Fin n → Spacetime) × (Fin n → Spacetime) =>
    (pairTime u.1 u.2,pairSpace u.1 u.2)) := by
  have flip : Continuous flipTime := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    by_cases h : i = timeAxis <;> simp [h] <;> fun_prop
  have sp : Continuous spatial := by unfold spatial; fun_prop
  have c (i : Fin (n+n)) : Continuous (fun u : (Fin n → Spacetime) × (Fin n → Spacetime) =>
      twin flipTime u.1 u.2 i) := by
    cases i using Fin.addCases <;> simp only [twinLeft,twinRight] <;> fun_prop
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (timeCont.comp (c i))).mul continuous_const
  · apply continuous_pi
    exact fun i => sp.comp (c i)

theorem continuousAtOfGram {α : Type} [TopologicalSpace α] (V : α → H.carrier)
    (p : α) (e : ContinuousAt (fun u => inner ℂ (V u.1) (V u.2)) (p,p)) :
    ContinuousAt V p := by
  apply gramTendsto (H := H)
  · exact e.tendsto.comp (show Tendsto (fun y => (y,y)) (𝓝 p) (𝓝 (p,p)) from
      tendsto_id.prodMk_nhds tendsto_id)
  · exact e.tendsto.comp (show Tendsto (fun y => (p,y)) (𝓝 p) (𝓝 (p,p)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)

theorem sitesCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (ha : 0 ≤ a) (op : IsOpen U) (hp : Fits a b U p) :
    ContinuousAt (fun y => sharp A (atSites T l y)) p := by
  let V := fun y => sharp A (atSites T l y)
  have e : ContinuousAt (fun u => inner ℂ (V u.1) (V u.2)) (p,p) := by
    let E := {u : (Fin n → Spacetime) × (Fin n → Spacetime) | Fits a b U u.1 ∧ Fits a b U u.2}
    have he : E ∈ 𝓝 (p,p) :=
      (continuous_fst.continuousAt.eventually (fitsOpen op hp)).and
        (continuous_snd.continuousAt.eventually (fitsOpen op hp))
    have h : ContinuousOn (fun u => inner ℂ (V u.1) (V u.2)) E :=
      ((S.continuous _ (twin A.adjointLabel l l)).comp (pairContinuous n).continuousOn
        (fun _ h => ⟨timeOrder ha h.1 h.2,Set.mem_univ _⟩)).congr
          (fun _ h => siteGram S l ha h.1 h.2)
    exact h.continuousAt he
  exact continuousAtOfGram (H := H) V p e
#print axioms sitesCont
end SpectralTransfer
