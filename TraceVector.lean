import Compare
noncomputable section
open YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}

def selectedSource (P : Phases T) : PhaseSource T T.selected T.H T.theory := by
  let F (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) := PhaseSource T T.selected Z.1 Z.2
  change F ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  exact P.source _

def traceLetter (T : Hierarchy C) (r : ℝ) : Letter T :=
  ⟨T.toLabel 4 T.centeredTrace,0,r/2⟩

theorem traceGram (S : PhaseSource T T.selected T.H T.theory) {r : ℝ} (hr : 0 < r) :
    T.traceTwo r =
      inner ℂ (sharp T.theory [traceLetter T r]) (sharp T.theory [traceLetter T r]) := by
  let a := traceLetter T r
  have ha : above [a] := by simp [above,ordered,a,traceLetter,hr]
  have left : time (Hierarchy.timePair r 0) = -(r/2) := by
    rfl
  have right : time (Hierarchy.timePair r 1) = r/2 := by
    rfl
  have mono : StrictMono (fun i => time (Hierarchy.timePair r i)) := by
    intro i j hij
    have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    simp only [ei,ej,left,right]
    linarith
  let w := [turn T.theory a,a]
  have h1 : Hierarchy.imaginaryTimes (Hierarchy.timePair r) = fun i : Fin 2 => stamp (w.get i) := by
    funext i
    change (time (Hierarchy.timePair r i) : ℂ)*Complex.I = _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [left]; simp [w,stamp,turn,a,traceLetter,time,mul_comm]
    · rw [right]; simp [w,stamp,a,traceLetter,time,mul_comm]
  have h2 : Hierarchy.spatialPoints (Hierarchy.timePair r) =
      fun i : Fin 2 => spatial (w.get i).y := by
    funext i
    ext j
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp [Hierarchy.spatialPoints,Hierarchy.timePair,w,turn,a,traceLetter,spatial]
  have h3 : (fun _ : Fin 2 => T.toLabel 4 T.centeredTrace) = fun i : Fin 2 => (w.get i).l := by
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [w,turn,a,traceLetter,S.centeredAdjoint]
  have e := S.euclidean 2 (fun _ => ⟨4,T.centeredTrace⟩) _ mono
  rw [sharpGram S ha ha]
  change T.traceTwo r = value S w
  have f := sampleValue S w id
  rw [List.map_id] at f
  rw [← f]
  change S.wave 2 _ _ (fun _ => T.toLabel 4 T.centeredTrace) = T.traceTwo r at e
  rw [h1,h2,h3] at e
  exact e.symm

theorem traceNonzero (P : Phases T) (tr : T.TraceTest) :
    ∃ v : T.H.carrier, inner ℂ T.theory.fields.vacuum.1 v = 0 ∧ v ≠ 0 := by
  let S := selectedSource P
  have existsR : ∃ r, 0 < r ∧ T.traceTwo r ≠ 0 := by
    by_contra! e
    apply tr.excludes []
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [Hierarchy.wickProfile] using e r hr
  obtain ⟨r,hr,ne⟩ := existsR
  have ha : above [traceLetter T r] := by simp [above,ordered,traceLetter,hr]
  refine ⟨sharp T.theory [traceLetter T r],?_,?_⟩
  · have lim := (tendsto_const_nhds (x := T.theory.fields.vacuum.1)).inner
      (𝕜 := ℂ) (sharpLimit S ha)
    refine tendsto_nhds_unique lim ?_
    exact (tendsto_const_nhds (x := (0:ℂ))).congr' (Eventually.of_forall fun n =>
      (tr.centered (site (scaleN n) 0 (r/2) Complex.I)).symm)
  intro eq
  apply ne
  rw [traceGram S hr,eq,inner_zero_left]
#print axioms traceNonzero
end SpectralTransfer
