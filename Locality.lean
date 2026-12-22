import Recut
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 240000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {v w : List (Letter T)} {a b δ τ : ℝ} {U : Set Spacetime}

def flat (a b : ℝ) (v : List (Letter T)) :=
  ∀ q ∈ v, time q.y = 0 ∧ q.h ∈ Set.Ioo a b

def insideBox (U : Set Spacetime) (v : List (Letter T)) :=
  ∀ q ∈ v, q.y ∈ U

abbrev BoxWord (T : Hierarchy C) (a b : ℝ) (U : Set Spacetime) :=
  {u : SlabWord C a b // insideBox U (pointsOf T u.val)}

theorem eraseFlat {p : Spacetime} (hp : time p = 0) : eraseTime p = p := by
  ext i; by_cases hi : i = timeAxis
  · subst i; simp [eraseTime,show p timeAxis = 0 from hp]
  simp [eraseTime,hi]

theorem localWitness (recT : T.Reconstructed) (hv : above v)
    (ht : flat a b v) (hu : insideBox U v) :
    ∃ u : BoxWord T a b U, pointsOf T u.val.val = v := by
  let l := fun i => (v.get i).l
  let p : Points v.length := WithLp.toLp 2 (fun i => (v.get i).y)
  let g := fun i => (v.get i).h
  have hg : Good g :=
    ⟨fun i => hv.2 _ (List.get_mem _ _),fun i j hij => List.pairwise_iff_get.mp hv.1 i j hij⟩
  obtain ⟨u,e⟩ := realize recT l p hg (fun i => (ht _ (List.get_mem _ i)).2)
  have e' : chain T l (basePoints p) g = v := by
    unfold chain
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    change (⟨(v.get i).l,eraseTime (v.get i).y,(v.get i).h⟩ : Letter T) = _
    rw [eraseFlat (ht _ (List.get_mem _ i)).1]
  rw [e'] at e
  exact ⟨⟨u,by rw [e]; exact hu⟩,e⟩

theorem flatMove (hf : flat a b (v ++ w)) {d : Spacetime} (hd : time d = 0) :
    flat a b (v ++ w.map (move d)) := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact hf q (List.mem_append_left _ h)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  have h0 := hf u (List.mem_append_right _ hu)
  refine ⟨?_,h0.2⟩
  change time u.y + time d = 0
  rw [h0.1,hd,zero_add]

theorem releaseBy (F : List (Letter T) → Prop)
    (extend : ∀ {v w : List (Letter T)} {q : Letter T}, above (v ++ q::w) → ∀ d : Spacetime,
      (∀ᶠ t : ℝ in 𝓝 0, F (v ++ (q::w).map (move (t • d)))) → F (v ++ (q::w).map (move d)))
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (init : ∀ u, above u → flat a b u → insideBox U u → F u)
    (hv : insideBox U v) (h : above (v ++ w)) (hf : flat a b (v ++ w)) :
    F (v ++ w) := by
  generalize he : w.length = m
  induction m generalizing v w with
  | zero =>
    have hw := List.eq_nil_of_length_eq_zero he
    subst w; exact init _ h hf (by simpa using hv)
  | succ m ih =>
    obtain _ | ⟨q,w⟩ := w
    · simp at he
    simp only [List.length_cons,Nat.succ.injEq] at he
    let d := q.y - p
    have hq : time q.y = 0 := (hf q (by simp)).1
    have hd : time d = 0 := by change time q.y - time p = _; rw [hq,zero,sub_zero]
    have hn : time (-d) = 0 := by change -time d = _; simp [hd]
    have h' := appendMove h (-d)
    have h'' := flatMove hf hn
    let q' := move (-d) q
    let w' := w.map (move (-d))
    have hloc : ∀ᶠ t : ℝ in 𝓝 0, F
        (v ++ (q'::w').map (move (t • d))) := by
      have hm : Continuous (fun t : ℝ => q'.y + t • d) := by fun_prop
      have eq : q'.y = p := by change q.y + -(q.y-p) = _; abel
      filter_upwards [hm.continuousAt (x := 0) (op.mem_nhds (by simpa [eq] using hp))]
        with t ht
      have hz : time (t • d) = 0 := by change t * time d = _; simp [hd]
      have hv' : insideBox U (v ++ [move (t • d) q']) := by
        intro u hu
        rcases List.mem_append.mp hu with h|h
        · exact hv _ h
        rw [List.mem_singleton.mp h]
        exact ht
      have hi := appendMove h' (t • d)
      have hj := flatMove h'' hz
      change above (v ++ (q'::w').map (move (t • d))) at hi
      change flat a b (v ++ (q'::w').map (move (t • d))) at hj
      have e : v ++ (q'::w').map (move (t • d)) =
          (v ++ [move (t • d) q']) ++ w.map (move (t • d) ∘ move (-d)) := by
        simp [w',List.map_map]
      rw [e] at hi hj ⊢
      -- Induct on the number of unconstrained sites, allowing their coordinates to change.
      exact ih hv' hi hj (by simpa using he)
    have res := extend (v := v) (q := q') (w := w') h' d hloc
    have e : move (T := T) d ∘ move (-d) = id := by funext u; simp [move]
    change F (v ++ ((q::w).map (move (-d))).map (move d)) at res
    simpa only [List.map_map,e,List.map_id] using res

theorem releaseSites (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (init : ∀ u, above u → flat a b u → insideBox U u → annihilates A δ u)
    (hv : insideBox U v) (h : above (v ++ w)) (hf : flat a b (v ++ w)) :
    annihilates A δ (v ++ w) := by
  exact releaseBy _ (fun h d => freeSuffix S inv h d) op hp zero init hv h hf
end SpectralTransfer
