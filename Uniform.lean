import Suffix
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 280000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def tagged (v w : List (Letter T)) : List (Letter T × Bool) :=
  v.map (fun a => (a,false)) ++ w.map (fun a => (a,true))

def slidePart (b : Spacetime) (u : Letter T × Bool) :=
  if u.2 then move b u.1 else u.1

def taggedTurn (A : WightmanTheory H T.labels) (u : Letter T × Bool) :=
  (turn A u.1,u.2)

theorem taggedGram (A : WightmanTheory H T.labels) (v w : List (Letter T)) (b : Spacetime) :
    ((tagged v w).reverse.map (taggedTurn A) ++ tagged v w).map (slidePart b) =
    gramList A (v ++ w.map (move b)) (v ++ w.map (move b)) := by
  have ht : slidePart (T := T) b ∘ taggedTurn A = turn A ∘ slidePart b := by
    funext u; cases u with
    | mk a tag => cases tag <;> rfl
  have he : (tagged v w).map (slidePart b) = v ++ w.map (move b) := by
    simp [tagged,List.map_map,Function.comp_def,slidePart]
  rw [List.map_append,List.map_map,ht,← List.map_map,List.map_reverse,he]
  rfl

theorem uniformSuffix (S : PhaseSource T x H A) (v w : List (Letter T))
    (hv : ∀ b, above (v ++ w.map (move b))) :
    ∃ B : ℝ, ∀ b, ‖sharp A (v ++ w.map (move b))‖ ≤ B := by
  let L := (tagged v w).reverse.map (taggedTurn A) ++ tagged v w
  let l := fun i => (L.get i).1.l
  let h := fun i => (L.get i).1.h
  have ht (b : Spacetime) (i) : (slidePart b (L.get i)).h = h i := by
    unfold slidePart; split <;> rfl
  have hl (b : Spacetime) (i) : (slidePart b (L.get i)).l = l i := by
    unfold slidePart; split <;> rfl
  have hh : StrictMono h := by
    have h0 : ordered (L.map (slidePart 0)) := by
      unfold L; rw [taggedGram]; exact gramOrder (hv _) (hv _)
    rw [ordered,List.pairwise_map] at h0
    intro i j hij
    rw [← ht 0 i,← ht 0 j]
    exact List.pairwise_iff_get.mp h0 i j hij
  obtain ⟨B,_,hb⟩ := lineBound S l hh (show Complex.I ∈ upper by simp [upper])
  refine ⟨Real.sqrt B,fun b => ?_⟩
  let p : Points L.length := WithLp.toLp 2 fun i => (slidePart b (L.get i)).y
  have he : inner ℂ (sharp A (v ++ w.map (move b))) (sharp A (v ++ w.map (move b))) =
      lineWave S l h Complex.I p := by
    rw [sharpGram S (hv b) (hv b),← taggedGram,← sampleValue]
    change sample S L (slidePart b) = _
    simp only [sample,stamp,ht,hl]
    rfl
  have hle := hb.self_of_nhds p
  rw [← he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hle
  simpa using Real.sqrt_le_sqrt hle
#print axioms uniformSuffix
end SpectralTransfer
