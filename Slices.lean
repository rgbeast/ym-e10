import Paired
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {r : ℝ} {h : Fin n → ℝ}

def height (n : ℕ) (i : Fin n) : ℝ := i.val + 1

structure Good (h : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < h i
  mono : StrictMono h

theorem heightGood (n : ℕ) : Good (height n) where
  pos i := by unfold height; positivity
  mono _ _ hij := by unfold height; exact_mod_cast Nat.add_lt_add_right hij 1

def row (l : Fin n → T.labels.carrier) (h : Fin n → ℝ) (r : ℝ) (p : Points n) :
    Fin n → Letter T := fun i => ⟨l i,p i,r*h i⟩

theorem rowAbove (l : Fin n → T.labels.carrier) (hh : Good h) (hr : 0 < r)
    (p : Points n) : above (List.ofFn (row (T := T) l h r p)) := by
  constructor
  · rw [ordered,List.pairwise_ofFn]
    exact fun _ _ hij => mul_lt_mul_of_pos_left (hh.mono hij) hr
  rw [List.forall_mem_ofFn_iff]
  exact fun i => mul_pos hr (hh.pos i)

theorem twinStrict (hh : Good h) : StrictMono (twin Neg.neg h h) := by
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [twinLeft,neg_lt_neg_iff]
    apply hh.mono
    simp only [Fin.lt_def,Fin.val_rev,Fin.val_castAdd] at *
    omega
  · simp only [twinLeft,twinRight]
    exact lt_trans (neg_neg_of_pos (hh.pos _)) (hh.pos _)
  · simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd] at hij
    omega
  · simp only [twinRight]
    apply hh.mono
    simpa using hij

theorem valueOfFn (S : PhaseSource T x H A) (f : Fin n → Letter T) :
    value S (List.ofFn f) =
    S.wave n (fun i => stamp (f i)) (fun i => spatial (f i).y) (fun i => (f i).l) := by
  let eval := fun (m : ℕ) (g : Fin m → Letter T) => S.wave m
    (fun i => stamp (g i)) (fun i => spatial (g i).y) (fun i => (g i).l)
  have e {m k : ℕ} (g : Fin m → Letter T) (u : Fin k → Letter T)
      (h : m = k) (he : ∀ i, g i = u (i.cast h)) : eval m g = eval k u := by
    subst k
    rw [show g = u from funext he]
  exact e (List.ofFn f).get f (by simp) (by intro i; rw [List.get_ofFn])

def state (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (h : Fin n → ℝ) (r : ℝ) (p : Points n) :=
  sharp A (List.ofFn (row (T := T) l h r p))

theorem stateGram (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) (p q : Points n) :
    inner ℂ (state A l h r p) (state A l h r q) =
    lineWave S (twin A.adjointLabel l l) (twin Neg.neg h h) (r*Complex.I) (pack p q) := by
  unfold state
  rw [sharpGram S (rowAbove l hh hr p) (rowAbove l hh hr q),gramList,← twinList,
    valueOfFn,onSlice]
  let u := twin (turn A) (row l h r p) (row l h r q)
  have et : (fun i => stamp (u i)) = Hierarchy.complexShift r (twin Neg.neg h h) (pack p q) := by
    funext i
    cases i using Fin.addCases <;> simp [u,stamp,turn,row,Hierarchy.complexShift,mul_comm]
  have es : (fun i => spatial (u i).y) = Hierarchy.spatialPoints (pack p q) := by
    funext i
    cases i using Fin.addCases <;> simp [u,row,turn,Hierarchy.spatialPoints]
  have el : (fun i => (u i).l) = twin A.adjointLabel l l := by
    funext i
    cases i using Fin.addCases <;> simp [u,row,turn]
  rw [et,es,el]

theorem packCont (n : ℕ) : Continuous (fun u : Points n × Points n => pack u.1 u.2) :=
  (packed n).continuous.comp (WithLp.prod_continuous_toLp 2 (Points n) (Points n))

theorem stateCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) : Continuous (state A l h r) := by
  have hc := (lineCont S (twin A.adjointLabel l l) (twinStrict hh)
    (show (r:ℂ)*Complex.I ∈ upper by simp [upper,hr])).comp (packCont n)
  have hc' : Continuous (fun u : Points n × Points n =>
      inner ℂ (state A l h r u.1) (state A l h r u.2)) := by
    simp only [stateGram S l hh hr]
    exact hc
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply gramTendsto (H := H)
  · exact (hc'.comp (show Continuous fun q : Points n => (q,q) from
      continuous_id.prodMk continuous_id)).continuousAt
  · exact (hc'.comp (show Continuous fun q : Points n => (p,q) from
      continuous_const.prodMk continuous_id)).continuousAt

theorem stateBound (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (hh : Good h) (hr : 0 < r) : ∃ B : ℝ, ∀ p, ‖state A l h r p‖ ≤ B := by
  obtain ⟨B,_,hb⟩ := lineBound S (twin A.adjointLabel l l) (twinStrict hh)
    (show (r:ℂ)*Complex.I ∈ upper by simp [upper,hr])
  refine ⟨Real.sqrt B,fun p => ?_⟩
  have h := hb.self_of_nhds (pack p p)
  rw [← stateGram S l hh hr,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at h
  simpa using Real.sqrt_le_sqrt h

def packetState (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (h : Fin n → ℝ) (r : ℝ) :=
  ∫ p, Hierarchy.tensorTest f p • state A l h r p

theorem packetIntegrable (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (f : Fin n → TestFunction) (hh : Good h) (hr : 0 < r) :
    Integrable fun p => Hierarchy.tensorTest f p • state A l h r p := by
  obtain ⟨g,hg,_⟩ := S.tensor n l f
  obtain ⟨B,hb⟩ := stateBound S l hh hr
  rw [← show ⇑g = Hierarchy.tensorTest f from funext hg]
  refine (g.integrable.norm.mul_const B).mono'
    (g.continuous.smul (stateCont S l hh hr)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)
#print axioms packetIntegrable
end SpectralTransfer
