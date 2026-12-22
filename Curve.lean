import Weak
import Translate
noncomputable section
open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def stamp (a : Letter T) := (time a.y:ℂ) + Complex.I * a.h
def sample {α : Type} (S : PhaseSource T x H A) (v : List α) (f : α → Letter T) :=
  S.wave v.length (fun i => stamp (f (v.get i)))
    (fun i => spatial (f (v.get i)).y) (fun i => (f (v.get i)).l)

theorem sampleValue {α : Type} (S : PhaseSource T x H A) (v : List α)
    (f : α → Letter T) : sample S v f = value S (v.map f) := by
  let eval := fun (n : ℕ) (g : Fin n → Letter T) => S.wave n
    (fun i => stamp (g i)) (fun i => spatial (g i).y) (fun i => (g i).l)
  have e {m n : ℕ} (g : Fin m → Letter T) (k : Fin n → Letter T)
      (h : m = n) (he : ∀ i, g i = k (i.cast h)) : eval m g = eval n k := by
    subst n
    rw [show g = k from funext he]
  exact e (fun i => f (v.get i)) (v.map f).get (by simp)
    (by intro i; simp [List.get_eq_getElem])

theorem sampleInside {α : Type} {v : List α} {f : α → Letter T}
    (h : ordered (v.map f)) :
    (fun i => stamp (f (v.get i))) ∈ Hierarchy.orderedTube v.length := by
  rw [ordered,List.pairwise_map] at h
  intro i j hij
  simpa [stamp] using List.pairwise_iff_get.mp h i j hij

def along (s : Letter T → ℝ) (z : ℂ) (a : Letter T) : Letter T :=
  ⟨a.l,a.y + pureTime (z.im*s a),a.h-z.re*s a⟩

theorem timeAlong (s : Letter T → ℝ) (z : ℂ) (a : Letter T) :
    stamp (along s z a) = stamp a - Complex.I * z * s a := by
  simp [stamp,along,time,pureTime]
  linear_combination (-(Complex.I:ℂ) * (s a:ℂ)) * (Complex.re_add_im z) +
    ((z.im:ℂ) * (s a:ℂ)) * Complex.I_sq

theorem spaceAlong (s : Letter T → ℝ) (z : ℂ) (a : Letter T) :
    spatial (along s z a).y = spatial a.y := by
  ext j
  simp [spatial,along,pureTime]

def chart (v w : List (Letter T)) : List (Letter T ⊕ Letter T) :=
  v.reverse.map Sum.inl ++ w.map Sum.inr

def both (A : WightmanTheory H T.labels) (s : Letter T → ℝ) (b z : ℂ) :
    Letter T ⊕ Letter T → Letter T := Sum.elim (turn A ∘ along s b) (along s z)

theorem chartEq (A : WightmanTheory H T.labels) (s : Letter T → ℝ) (b z : ℂ)
    (v w : List (Letter T)) :
    (chart v w).map (both A s b z) =
      gramList A (v.map (along s b)) (w.map (along s z)) := by
  simp only [gramList,chart,List.map_append,List.map_map,← List.map_reverse]
  rfl

theorem bothSpace (s : Letter T → ℝ) (b z : ℂ) (i : Letter T ⊕ Letter T) :
    spatial (both A s b z i).y = spatial (both A s 0 0 i).y := by
  cases i <;> simp [both,turn,spaceAlong]

theorem bothTime (s : Letter T → ℝ) (i : Letter T ⊕ Letter T) :
    Continuous fun z : ℂ => stamp (both A s z z i) := by
  cases i with
  | inl a =>
    have e (b : ℂ) : stamp (turn A (along s b a)) = starRingEnd ℂ (stamp (along s b a)) := by
      simp [stamp,turn]
    change Continuous (fun z : ℂ => stamp (turn A (along s z a)))
    simp only [e,timeAlong]
    fun_prop
  | inr a =>
    change Continuous (fun z : ℂ => stamp (along s z a))
    simp only [timeAlong]
    fun_prop

theorem bothHol (s : Letter T → ℝ) (b : ℂ) (i : Letter T ⊕ Letter T) :
    Differentiable ℂ fun z => stamp (both A s b z i) := by
  cases i
  · simp only [both,Sum.elim_inl]; fun_prop
  · simp only [both,Sum.elim_inr,timeAlong]; fun_prop

theorem curveAnalytic (S : PhaseSource T x H A) (v : List (Letter T)) (s : Letter T → ℝ)
    {U : Set ℂ} (ho : IsOpen U) (hu : ∀ z ∈ U, above (v.map (along s z)))
    (w : H.carrier) :
    AnalyticOnNhd ℂ (fun z => inner ℂ w (sharp A (v.map (along s z)))) U := by
  let L := chart v v
  let f := both A s
  let space := fun i => spatial (f 0 0 (L.get i)).y
  let labels := fun i => (f 0 0 (L.get i)).l
  let t := fun b z i => stamp (f b z (L.get i))
  have ok (b z) (hb : b ∈ U) (hz : z ∈ U) : t b z ∈ Hierarchy.orderedTube L.length := by
    apply sampleInside
    rw [show L.map (f b z) = _ from chartEq A s b z v v]
    exact gramOrder (hu b hb) (hu z hz)
  have eq (b z) (hb : b ∈ U) (hz : z ∈ U) :
      inner ℂ (sharp A (v.map (along s b))) (sharp A (v.map (along s z))) =
        S.wave L.length (t b z) space labels := by
    rw [sharpGram S (hu b hb) (hu z hz),← chartEq,← sampleValue]
    have hs : (fun i => spatial (f b z (L.get i)).y) = space :=
      funext fun i => bothSpace s b z _
    have hl : (fun i => (f b z (L.get i)).l) = labels := by
      funext i
      have e (j) : (both A s b z j).l = (both A s 0 0 j).l := by cases j <;> rfl
      exact e _
    unfold sample
    rw [hs,hl]
  apply weakAnalytic (H := H) ho (fun z => sharp A (v.map (along s z)))
  · have hc : Continuous (fun z => t z z) := by
      apply continuous_pi
      intro i
      exact bothTime (A := A) s (L.get i)
    exact ((S.continuous L.length labels).comp
      (f := fun z => (t z z,space)) ((hc.prodMk continuous_const).continuousOn)
      (fun z hz => ⟨ok z z hz hz,Set.mem_univ _⟩)).congr fun z hz => eq z z hz hz
  · intro b hb
    have hd : Differentiable ℂ (t b) :=
      differentiable_pi.mpr fun i => bothHol (A := A) s b (L.get i)
    exact ((S.holomorphic L.length labels space).comp hd.differentiableOn
      (fun z hz => ok b z hb hz)).congr fun z hz => eq b z hb hz
#print axioms curveAnalytic
end SpectralTransfer
