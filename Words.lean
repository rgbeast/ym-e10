import Span
import Trains

noncomputable section
open YangMills YangMills.Wilson YangMills.Wilson.ObservablePhases
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

structure PositiveWord (C : WilsonFamily G) where
  w : SeparatedWord C
  positive : ∀ x ∈ w.val.map Prod.fst, 0 < x timeAxis

def advance (s : ℝ) (x : Spacetime) : Spacetime :=
  x + EuclideanSpace.single timeAxis s

def flipTime (x : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun a => if a = timeAxis then -x a else x a)

lemma flip_inj : Function.Injective flipTime := by
  have inv : Function.Involutive flipTime := by
    intro x
    ext i
    by_cases hi : i = timeAxis <;> simp [flipTime,hi]
  exact inv.injective

def later (s : ℝ) (A : PositiveWord C) : Word C :=
  A.w.val.map (fun p => (advance s p.1,p.2))

def crossWord (D : WilsonData R C) (A B : PositiveWord C) (s t : ℝ) : Word C :=
  reflected D (later s A) ++ later t B

theorem crossNodup (D : WilsonData R C) (A B : PositiveWord C) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ((crossWord D A B s t).map Prod.fst).Nodup := by
  have key : (crossWord D A B s t).map Prod.fst =
      ((A.w.val.map Prod.fst).map (flipTime ∘ advance s)).reverse ++
      (B.w.val.map Prod.fst).map (advance t) := by
    simp only [crossWord, reflected, later, List.map_append, List.map_map,
      List.map_reverse]
    rfl
  have inj (r : ℝ) : Function.Injective (advance r) := fun _ _ e => add_right_cancel e
  rw [key,List.nodup_append]
  refine ⟨List.nodup_reverse.mpr (A.w.property.map (flip_inj.comp (inj s))), B.w.property.map (inj t), ?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have contra := congrArg (fun z : Spacetime => z timeAxis) he
  simp [Function.comp,flipTime,advance] at contra
  linarith [A.positive x hx,B.positive y hy]

def crossTerm (T : Hierarchy C) (D : WilsonData R C) (A B : PositiveWord C)
    (s t : ℝ) (z : ℂ) (p : Option T.Character) :=
  (z * ObservablePhases.read T p (crossWord D A B s t)).re

lemma crossReading (T : Hierarchy C) (D : WilsonData R C) (A B : PositiveWord C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) : Reading T (crossTerm T D A B s t z) := by
  let w := crossWord D A B s t
  apply Reading.atom (fun i : Fin w.length => T.project (w.get i).2)
    (WithLp.toLp 2 (fun i : Fin w.length => (w.get i).1)) _ z
  change Function.Injective (fun i : Fin w.length => (w.get i).1)
  intro i j he
  have hget := List.nodup_iff_injective_get.mp (crossNodup D A B hs ht)
  let i' : Fin (w.map Prod.fst).length := ⟨i.val, by simp⟩
  let j' : Fin (w.map Prod.fst).length := ⟨j.val, by simp⟩
  have e : (w.map Prod.fst).get i' = (w.map Prod.fst).get j' := by
    simpa [i',j', List.get_eq_getElem] using he
  have hij := congrArg Fin.val (hget e)
  exact Fin.ext hij

def pairWord (D : WilsonData R C) (A : PositiveWord C) (s t : ℝ) : Word C :=
  reflected D (later s A) ++ later t A

theorem pairNodup (D : WilsonData R C) (A : PositiveWord C) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : ((pairWord D A s t).map Prod.fst).Nodup := by
  exact crossNodup D A A hs ht

def term (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    (s t : ℝ) (z : ℂ) (p : Option T.Character) :=
  (z * ObservablePhases.read T p (pairWord D A s t)).re

lemma termReading (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) : Reading T (term T D A s t z) := by
  exact crossReading T D A A hs ht z

def difference (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    (h t : ℝ) (p : Option T.Character) :=
  term T D A 0 t 1 p + term T D A h t (-1) p +
    (term T D A 0 (t+h) (-1) p + term T D A h (t+h) 1 p)

theorem differenceReading (T : Hierarchy C) (D : WilsonData R C) (A : PositiveWord C)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    Reading T (difference T D A h t) :=
  .add (.add (termReading T D A le_rfl ht 1) (termReading T D A hh ht (-1)))
    (.add (termReading T D A le_rfl (add_nonneg ht hh) (-1))
      (termReading T D A hh (add_nonneg ht hh) 1))
#print axioms differenceReading
end SpectralTransfer
