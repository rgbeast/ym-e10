import Curve
noncomputable section
open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def upBy (r : ℝ) (a : Letter T) : Letter T := {a with h := a.h + r}

theorem upAbove {v : List (Letter T)} (hv : above v) {r : ℝ} (hr : 0 ≤ r) :
    above (v.map (upBy r)) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hv.1.imp fun h => by simpa [upBy] using h
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact add_pos_of_pos_of_nonneg (hv.2 c hc) hr

def zone (v : List (Letter T)) := {z : ℂ | ∀ a ∈ v, z.re < a.h}
theorem zoneOpen (v : List (Letter T)) : IsOpen (zone v) := by
  induction v with
  | nil => simp [zone]
  | cons a v ih =>
    have e : zone (a::v) = {z : ℂ | z.re < a.h} ∩ zone v := by
      ext z; simp [zone]
    rw [e]
    exact (isOpen_lt Complex.continuous_re continuous_const).inter ih

theorem zoneConnected (v : List (Letter T)) : IsPreconnected (zone v) := by
  have h : Convex ℝ (zone v) := by
    intro z hz w hw a b ha hb e c hc
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    have u := hz c hc
    have t := hw c hc
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_add] at e
      simpa [← ha,e] using t
    nlinarith [mul_lt_mul_of_pos_left u ha,mul_le_mul_of_nonneg_left t.le hb,
      congrArg (fun r => r*c.h) e]
  exact h.isPreconnected

def walk (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v) :
    Orbit A (sharp A v) where
  U := zone v
  connected := zoneConnected v
  contains t ht a ha := by simpa using lt_of_le_of_lt (neg_nonpos.mpr ht) (hv.2 a ha)
  V z := sharp A (v.map (along (fun _ => 1) z))
  analytic w := by
    apply curveAnalytic S v _ (zoneOpen _) _ w
    intro z hz
    constructor
    · rw [ordered,List.pairwise_map]
      exact hv.1.imp fun h => by simpa [along] using h
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    simpa [along] using hz c hc
  realTime a := by
    rw [← sharpMove S hv]
    have e : along (T := T) (fun _ => 1) (a*Complex.I) = move (pureTime a) := by
      funext u
      simp [along,move]
    rw [e]

theorem walkValue (S : PhaseSource T x H A) {v : List (Letter T)}
    (hv : above v) (t : ℝ) :
    (walk S hv).V (-t:ℝ) = sharp A (v.map (upBy t)) := by
  have e : along (T := T) (fun _ => 1) (-t:ℝ) = upBy t := by
    funext u
    simp [along,upBy,pureTime]
  change sharp A (v.map _) = _
  rw [e]

theorem gramShift (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) (t : ℝ) :
    value S ((gramList A v w).map (upBy t)) = value S (gramList A v w) := by
  let L := gramList A v w
  let a := fun i => stamp (L.get i)
  let p := fun i => spatial (L.get i).y
  let l := fun i => (L.get i).l
  let F := fun z : ℂ => S.wave L.length (fun i => a i - Complex.I*z) p l
  have h : StrictMono (fun i => (L.get i).h) :=
    fun _ _ hij => List.pairwise_iff_get.mp (gramOrder (A := A) hv hw) _ _ hij
  have hol : AnalyticOnNhd ℂ F Set.univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    apply (S.holomorphic L.length l p).comp (f := fun z i => a i - Complex.I*z)
    · fun_prop
    intro z _ i j hij
    simpa [a,stamp] using h hij
  have eq : ∀ b : ℝ, F (b*Complex.I) = value S L := by
    intro b
    have gm : L.map (move (pureTime b)) =
        gramList A (v.map (move (pureTime b))) (w.map (move (pureTime b))) := by
      simp only [L,gramList,List.map_append,List.map_map,← List.map_reverse]
      rfl
    have g : F (b*Complex.I) = value S (L.map (move (pureTime b))) := by
      rw [← sampleValue]
      have tt : (fun i => a i - Complex.I*(b*Complex.I)) =
          fun i => stamp (move (pureTime b) (L.get i)) := by
        funext i
        simp [a,stamp,move,time,pureTime,← mul_assoc,mul_right_comm Complex.I (b:ℂ)]
        ring_nf
      have sp : (fun i => spatial (move (pureTime b) (L.get i)).y) = p := by
        funext i
        ext j
        simp [move,p,spatial,pureTime]
      unfold sample F
      rw [tt,sp]
      rfl
    rw [g,gm,← sharpGram S (moveAbove hv _) (moveAbove hw _),sharpMove S hv,sharpMove S hw]
    let B : H.carrier →ₗᵢ[ℂ] H.carrier :=
      ⟨(A.translations.operator (pureTime b)).toLinearMap,A.translations.unitary _⟩
    exact (B.inner_map_map _ _).trans (sharpGram S hv hw)
  have e := imaginaryAxis F (fun _ => value S L) isPreconnected_univ
    (Set.mem_univ _) hol analyticOnNhd_const eq (Set.mem_univ ((-t:ℝ):ℂ))
  have tt : (fun i => a i - Complex.I*(-t:ℝ)) = fun i => stamp (upBy t (L.get i)) := by
    funext i
    simp [a,stamp,upBy]; ring
  rw [← sampleValue]
  unfold F at e
  rw [tt] at e
  exact e

theorem walkPair (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    inner ℂ (sharp A (v.map (upBy s))) (sharp A (v.map (upBy t))) =
    inner ℂ (sharp A v) ((walk S hv).V (-(s+t):ℝ)) := by
  rw [walkValue,sharpGram S (upAbove hv hs) (upAbove hv ht),
    sharpGram S hv (upAbove hv (add_nonneg hs ht)),
    ← gramShift S (upAbove hv hs) (upAbove hv ht) s]
  have e : upBy s ∘ turn A ∘ upBy s = turn A := by
    funext a; simp [upBy,turn]
  have e' : upBy (T := T) s ∘ upBy t = upBy (s+t) := by
    funext a; simp [upBy,add_assoc,add_comm t]
  simp only [gramList,List.map_append,List.map_map,← List.map_reverse,e,e']
#print axioms walkPair
end SpectralTransfer
