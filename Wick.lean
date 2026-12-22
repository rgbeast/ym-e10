import Walk
noncomputable section
open YangMills YangMills.Reconstruction YangMills.Wilson YangMills.Wilson.ObservablePhases
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def eraseTime (p : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun i => if i = timeAxis then 0 else p i)

def encode (T : Hierarchy C) (p : Spacetime × C.Token) : Letter T :=
  ⟨WilsonData.physicalLabel T p.2,eraseTime p.1,time p.1⟩

def pointsOf (T : Hierarchy C) (v : PositiveWord C) := v.w.val.map (encode T)
def chronological (v : PositiveWord C) :=
  v.w.val.Pairwise (fun a b => time a.1 < time b.1)

theorem pointsAbove {v : PositiveWord C} (h : chronological v) :
    above (pointsOf T v) := by
  constructor
  · rw [ordered,pointsOf,List.pairwise_map]
    exact h
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact v.positive b.1 (List.mem_map_of_mem hb)

theorem readValue (S : PhaseSource T x H A) (v : Word C)
    (hv : ordered (v.map (encode T))) :
    ObservablePhases.read T (some x) v = value S (v.map (encode T)) := by
  rw [← sampleValue]
  rw [ordered,List.pairwise_map] at hv
  let p : Points v.length := WithLp.toLp 2 (fun i => (v.get i).1)
  have h : StrictMono (fun i => time (p i)) :=
    fun i j hij => List.pairwise_iff_get.mp hv i j hij
  have e := S.euclidean v.length (fun i => T.project (v.get i).2) p h
  have t : Hierarchy.imaginaryTimes p = fun i => stamp (encode T (v.get i)) := by
    funext i
    simp [Hierarchy.imaginaryTimes,p,stamp,encode,time,eraseTime,mul_comm]
  have s : Hierarchy.spatialPoints p = fun i => spatial (encode T (v.get i)).y := by
    funext i
    ext j
    simp [Hierarchy.spatialPoints,p,encode,spatial,eraseTime]
  rw [t,s] at e
  exact e.symm

theorem crossEncode (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (v w : PositiveWord C) (s t : ℝ) :
    (crossWord D v w s t).map (encode T) =
      gramList A ((pointsOf T v).map (upBy s)) ((pointsOf T w).map (upBy t)) := by
  have mv (a : ℝ) (p : Spacetime × C.Token) :
      encode T (advance a p.1,p.2) = upBy a (encode T p) := by
    have he : eraseTime (advance a p.1) = eraseTime p.1 := by
      ext i; by_cases hi : i = timeAxis <;> simp [eraseTime,advance,hi]
    simp only [encode,upBy,he]
    simp [time,advance]
  have fv (p : Spacetime × C.Token) :
      encode T (flipTime p.1,D.starToken p.2) = turn A (encode T p) := by
    have he : eraseTime (flipTime p.1) = eraseTime p.1 := by
      ext i; by_cases hi : i = timeAxis <;> simp [eraseTime,flipTime,hi]
    simp only [encode,turn,he,ad.respects,S.commonAdjoint]
    simp [time,flipTime]
  let f := fun p : Spacetime × C.Token => (flipTime p.1,D.starToken p.2)
  change ((later s v).reverse.map f ++ later t w).map (encode T) = _
  rw [List.map_append,List.map_map,show encode T ∘ f = turn A ∘ encode T from funext fv,
    ← List.map_map,List.map_reverse]
  have hm (v : PositiveWord C) (a : ℝ) : (later a v).map (encode T) = (pointsOf T v).map (upBy a) := by
    unfold later pointsOf
    rw [List.map_map,List.map_map]
    exact congrArg (fun g => v.w.val.map g) (funext (mv a))
  rw [hm,hm]
  rfl

theorem pairEncode (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    (v : PositiveWord C) (s t : ℝ) :
    (pairWord D v s t).map (encode T) =
      gramList A ((pointsOf T v).map (upBy s)) ((pointsOf T v).map (upBy t)) := by
  exact crossEncode S ad v v s t

theorem wickIdentity (S : PhaseSource T x H A) (ad : D.AdjointOn T)
    {v : PositiveWord C} (hv : chronological v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ObservablePhases.read T (some x) (pairWord D v s t) =
    inner ℂ (sharp A (pointsOf T v)) ((walk S (pointsAbove hv)).V (-(s+t):ℝ)) := by
  have ha := pointsAbove (T := T) hv
  have ho : ordered ((pairWord D v s t).map (encode T)) := by
    rw [pairEncode S ad]; exact gramOrder (upAbove ha hs) (upAbove ha ht)
  rw [readValue S _ ho,pairEncode S ad,← sharpGram S (upAbove ha hs) (upAbove ha ht)]
  exact walkPair S ha hs ht
#print axioms wickIdentity
end SpectralTransfer
