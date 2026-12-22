import Forms
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {h t : ℝ}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {J : Type} [Fintype J] {v : J → PositiveWord C}

theorem centeredInc (S : PhaseSource T x H A) {w : PositiveWord C}
    (hw : chronological w) (hh : 0 ≤ h) :
    inner ℂ A.fields.vacuum.1 (inc A w h 0) = 0 := by
  have nil : above (T := T) [] := by simp [above,ordered]
  have eq : A.fields.vacuum.1 = sharp A [] :=
      by simpa [regular,FieldSystem.vector] using sharpLimit S nil
  have u := pointsAbove (T := T) hw
  have e (s : ℝ) (hs : 0 ≤ s) :
      inner ℂ A.fields.vacuum.1 (shiftSharp A w s) = value S (pointsOf T w) := by
    rw [eq,shiftSharp,sharpGram S nil (upAbove u hs)]
    simpa [gramList] using gramShift S nil u s
  rw [inc,zero_add,inner_sub_right,e 0 le_rfl,e h hh,sub_self]

theorem centeredPacket (S : PhaseSource T x H A)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) :
    inner ℂ A.fields.vacuum.1 (packetVector A v c h 0) = 0 := by
  rw [packetVector,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right,centeredInc S (hv i) hh,mul_zero]

def packetWalk (S : PhaseSource T x H A) (hv : ∀ i, chronological (v i)) (c : J → ℂ)
    (hh : 0 ≤ h) : Orbit A (packetVector A v c h 0) where
  U := zone (Finset.univ.toList.flatMap (fun i => pointsOf T (v i)))
  connected := zoneConnected _
  contains t ht a ha := by
    obtain ⟨i,_,ha⟩ := List.mem_flatMap.mp ha
    simpa using lt_of_le_of_lt (neg_nonpos.mpr ht) ((pointsAbove (T := T) (hv i)).2 a ha)
  V z := ∑ i, c i • ((walk S (pointsAbove (hv i))).V z -
    (walk S (upAbove (pointsAbove (hv i)) hh)).V z)
  analytic w := by
    simp only [inner_sum,inner_smul_right,inner_sub_right]
    apply Finset.analyticOnNhd_fun_sum
    intro i _ z hz
    have mem : z ∈ zone (pointsOf T (v i)) := fun a ha =>
      hz a (List.mem_flatMap.mpr ⟨i,by simp,ha⟩)
    have more : z ∈ zone ((pointsOf T (v i)).map (upBy h)) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact lt_of_lt_of_le (mem b hb) (le_add_of_nonneg_right hh)
    exact analyticAt_const.mul (((walk S (pointsAbove (hv i))).analytic w z mem).sub
      ((walk S (upAbove (pointsAbove (hv i)) hh)).analytic w z more))
  realTime r := by
    have ez : upBy (T := T) 0 = id := by funext a; simp [upBy]
    simp only [Orbit.realTime,packetVector,map_sum,map_smul,inc,shiftSharp,ez,List.map_id,
      zero_add,map_sub]

theorem packetWalkValue (S : PhaseSource T x H A) (hv : ∀ i, chronological (v i))
    (c : J → ℂ) (hh : 0 ≤ h) (t : ℝ) :
    (packetWalk S hv c hh).V (-t:ℝ) = packetVector A v c h t := by
  have add : upBy (T := T) t ∘ upBy h = upBy (t+h) := by
    funext a; simp [upBy,add_assoc,add_comm h t]
  simp only [packetWalk,walkValue,List.map_map,add,packetVector,inc,shiftSharp]

theorem packetLaplace (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    quadratic T D v c h t (some x) =
      ∫ p, Real.exp (-t*time p) ∂A.energyMomentum.diagonal (packetVector A v c h 0) := by
  rw [quadraticGram S ad hv c hh ht,← packetWalkValue S hv c hh t,
      orbitLaplace S.axioms.w0 _ ht]
  apply integral_congr_ae
  filter_upwards [positiveSupport S.axioms.w0 _ (centeredPacket S hv c hh)] with p hp
  simp [heat,max_eq_left hp.le]

theorem packetZero (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (hv : ∀ i, chronological (v i)) (c : J → ℂ) (hh : 0 ≤ h) :
    quadratic T D v c h 0 (some x) = ‖packetVector A v c h 0‖^2 := by
  rw [quadraticGram S ad hv c hh le_rfl]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _
#print axioms packetLaplace
#print axioms centeredPacket
end SpectralTransfer
