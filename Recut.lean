import Uniform
noncomputable section
open MeasureTheory YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}
    {v w : List (Letter T)} {a : Letter T} {δ : ℝ}

theorem turnTwice (S : PhaseSource T x H A) (r : T.Reconstructed)
    (ad : D.AdjointOn T) : Function.Involutive (turn A) := by
  have e (l : T.labels.carrier) : A.adjointLabel (A.adjointLabel l) = l := by
    have h : Function.Surjective (WilsonData.physicalLabel T) := r.covers.comp r.represents
    obtain ⟨u,rfl⟩ := h l
    rw [S.commonAdjoint,← ad.respects,← ad.respects,D.star_involutive u]
  intro u
  simp [turn,e]

theorem appendAbove : above (v ++ w) ↔
    above v ∧ above w ∧ ∀ a ∈ v, ∀ b ∈ w, a.h < b.h := by
  simp only [above,ordered,List.pairwise_append,List.mem_append]
  grind

theorem appendMove (h : above (v ++ w)) (b : Spacetime) :
    above (v ++ w.map (move b)) := by
  obtain ⟨hv,hw,hh⟩ := appendAbove.mp h
  refine appendAbove.mpr ⟨hv,moveAbove hw b,?_⟩
  intro a ha u hu
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
  exact hh a ha d hd

theorem middle {t : ℝ} (ht : 0 < t) (hv : ∀ x ∈ v, x.h < t) :
    ∃ c : ℝ, 0 < c ∧ c < t ∧ ∀ x ∈ v, x.h < c := by
  induction v with
  | nil => exact ⟨t/2,half_pos ht,half_lt_self ht,by simp⟩
  | cons u v ih =>
    obtain ⟨c,hc,hct,hv'⟩ := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
    obtain ⟨s,hs,hst⟩ := exists_between (max_lt hct (hv u (by simp)))
    obtain ⟨hcs,hus⟩ := max_lt_iff.mp hs
    exact ⟨s,hc.trans hcs,hst,by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact hus
      · exact (hv' x h).trans hcs⟩

theorem cutExists (h : above (v ++ a::w)) :
    ∃ c : ℝ, 0 < c ∧ (∀ u ∈ v, u.h < c) ∧ ∀ u ∈ a::w, c < u.h := by
  obtain ⟨_,hw,hb⟩ := appendAbove.mp h
  obtain ⟨c,hc,hca,he⟩ := middle (hw.2 a (by simp)) (v := v) fun u hu => hb u hu a (by simp)
  refine ⟨c,hc,he,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with h|h
  · exact h.symm ▸ hca
  exact hca.trans ((List.pairwise_cons.mp hw.1).1 u h)

def prefixBra (A : WightmanTheory H T.labels) (v : List (Letter T)) (c : ℝ) :=
  (v.map (upBy (-c))).reverse.map (turn A) ++ v.map (upBy c)

theorem lowerAbove (hw : above w) {c : ℝ} (hr : ∀ u ∈ w, c < u.h) :
    above (w.map (upBy (-c))) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hw.1.imp fun h => by simpa [upBy] using h
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  simpa [upBy,← sub_eq_add_neg] using hr u hu

theorem braAbove (A : WightmanTheory H T.labels) (h : above (v ++ w))
    {c : ℝ} (hc : 0 < c) (hl : ∀ u ∈ v, u.h < c) (b : Spacetime) :
    above (prefixBra A v c ++ (w.map (upBy c)).map (move b)) := by
  have e : (v.map (upBy c) ++ (w.map (upBy c)).map (move b)) =
      (v ++ w.map (move b)).map (upBy c) := by
    simp only [List.map_append,List.map_map]
    rfl
  rw [prefixBra,List.append_assoc,e]
  refine appendAbove.mpr ⟨⟨?_,?_⟩,upAbove (appendMove h b) hc.le,?_⟩
  · rw [ordered,List.pairwise_map,List.pairwise_reverse,List.pairwise_map]
    exact (appendAbove.mp h).1.1.imp (by intro i j hij; simp [turn,upBy]; linarith)
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    change 0 < -(u.h + -c)
    linarith [hl u hu]
  intro x hx y hy
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  change -(u.h + -c) < q.h+c
  linarith [(appendAbove.mp h).1.2 u hu,(appendMove h b).2 q hq]

theorem recutList (inv : Function.Involutive (turn A)) (v w : List (Letter T))
    (c : ℝ) (b d : Spacetime) :
    (gramList A (v ++ w.map (move b)) (v ++ w.map (move d))).map (upBy (-c)) =
      gramList A (prefixBra A v c ++ (w.map (upBy c)).map (move b))
        ((w.map (upBy (-c))).map (move d)) := by
  have e : turn A ∘ turn A = id := funext inv
  have a : upBy (-c) ∘ turn A = turn A ∘ upBy c := by
    funext u; simp [turn,upBy,add_comm]
  simp only [gramList,prefixBra,List.reverse_append,List.map_append,← List.map_reverse,
    List.reverse_reverse,List.map_map,List.append_assoc]
  simp only [← Function.comp_assoc,e,a,Function.id_comp]
  rfl

theorem recut (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ w)) {c : ℝ} (hc : 0 < c) (hl : ∀ u ∈ v, u.h < c)
    (hr : ∀ u ∈ w, c < u.h) (b d : Spacetime) :
    inner ℂ (sharp A (v ++ w.map (move b))) (sharp A (v ++ w.map (move d))) =
    inner ℂ (sharp A (prefixBra A v c ++ (w.map (upBy c)).map (move b)))
      (A.translations.operator d (sharp A (w.map (upBy (-c))))) := by
  have low := lowerAbove (appendAbove.mp h).2.1 hr
  rw [← sharpMove S low,sharpGram S (appendMove h b) (appendMove h d),
    ← gramShift S (appendMove h b) (appendMove h d) (-c),
    recutList inv,sharpGram S (braAbove A h hc hl b) (moveAbove low d)]

theorem movingSmall {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ a::w)) (b : Spacetime) (J : H.carrier →L[ℂ] E) :
    SmallJumps (fun t : ℝ => J (sharp A (v ++ (a::w).map (move (t • b))))) := by
  obtain ⟨c,hc,hl,hr⟩ := cutExists h
  let u := (a::w).map (upBy (-c))
  have low : above u := lowerAbove (appendAbove.mp h).2.1 hr
  let o := walk S low
  have hz : (0:ℂ) ∈ zone u := by
    intro j hj; simpa using low.2 j hj
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, (t:ℂ) ∈ zone u :=
    (Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      ((zoneOpen u).mem_nhds (by simpa using hz))
  obtain ⟨t,ht,ht'⟩ := (h0.and self_mem_nhdsWithin).exists
  obtain ⟨M,hM⟩ := uniformSuffix S _ _ (braAbove A h hc hl)
  let f := fun t : ℝ => sharp A (v ++ (a::w).map (move (t • b)))
  let g := fun t : ℝ =>
    sharp A (prefixBra A v c ++ ((a::w).map (upBy c)).map (move (t • b)))
  exact suffixSmall S.axioms.w0 J o
    (show 0 < t from ht') ht b (f := f) (g := g)
    (fun y x => recut S inv h hc hl hr (y • b) (x • b)) (M := M)
    (fun t => hM (t • b))

theorem freeSuffix (S : PhaseSource T x H A) (inv : Function.Involutive (turn A))
    (h : above (v ++ a::w)) (b : Spacetime)
    (localGap : ∀ᶠ t : ℝ in 𝓝 0, annihilates A δ (v ++ (a::w).map (move (t • b)))) :
    annihilates A δ (v ++ (a::w).map (move b)) := by
  have e := propagate (movingSmall S inv h b (A.energyMomentum.projection (band δ))) localGap 1
  simpa [annihilates] using e
#print axioms freeSuffix
end SpectralTransfer
