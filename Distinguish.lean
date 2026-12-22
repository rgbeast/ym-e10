import AgreeLine
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
open YangMills.Wilson.ObservablePhases YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 230000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x y : T.Character} {H I : HilbertSpace} {A : WightmanTheory H T.labels}
    {B : WightmanTheory I T.labels} {u : H.carrier} {z : I.carrier}
    {v w : List (Letter T)} {a b : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C} {n : ℕ} {h : Fin n → ℝ}

theorem vacuumSharp (S : PhaseSource T x H A) (hv : above v) :
    inner ℂ A.fields.vacuum.1 (sharp A v) = value S v := by
  have nil : above (T := T) [] := by simp [above,ordered]
  have eq : A.fields.vacuum.1 = sharp A [] := by
    simpa [regular,FieldSystem.vector] using sharpLimit S nil
  rw [eq,sharpGram S nil hv]
  rfl

theorem strictVacuum (S : PhaseSource T x H A) (l : Fin n → T.Tag)
    (p : Points n) (hv : Good (fun i => time (p i))) :
    T.correlation (some x) l p = inner ℂ A.fields.vacuum.1
      (sharp A (chain T (fun i => T.toLabel (l i).1 (l i).2)
        (basePoints p) (fun i => time (p i)))) := by
  rw [vacuumSharp S (chainAbove _ _ hv),chain,valueOfFn,← S.euclidean _ _ _ hv.mono]
  have e (i) : spatial (eraseTime (p i)) = spatial (p i) := by
    ext j

    simp [spatial,eraseTime]
  unfold Hierarchy.imaginaryTimes Hierarchy.spatialPoints
  simp [stamp,basePoints,e,
    show ∀ i, time (eraseTime (p i)) = 0 by intro i; simp [time,eraseTime],mul_comm]

theorem sampleVacuum (S : PhaseSource T x H A) (ha : 0 ≤ a) (w : Samples a b U Y K) :
    signature T x (w.word ha).w =
      inner ℂ A.fields.vacuum.1 (sharp A (pointsOf T (w.word ha))) := by
  have h := pointsAbove (T := T) (w.ordered ha)
  rw [vacuumSharp S h]
  exact readValue S _ h.1

def raiseTimes (p : Points n) (t : ℝ) : Points n :=
  WithLp.toLp 2 fun i => advance (t * height n i) (p i)

theorem raiseGood (p : Points n) (pos : ∀ i, 0 < time (p i))
    (hm : Monotone fun i => time (p i)) {t : ℝ} (ht : 0 < t) :
    Good (fun i => time (raiseTimes p t i)) := by
  have e (i) : time (raiseTimes p t i) = time (p i) + t * height n i := by
    simp [raiseTimes,time,advance]
  simp only [e]
  exact ⟨fun i => add_pos (pos i) (mul_pos ht ((heightGood n).pos i)),
    fun i j hij => add_lt_add_of_le_of_lt (hm hij.le) (mul_lt_mul_of_pos_left ((heightGood n).mono hij) ht)⟩

theorem breakTies (r : T.Reconstructed) (l : Fin n → T.Tag)
    (p : Points n) (hp : p ∈ WilsonFamily.separated n) (pos : ∀ i, 0 < time (p i))
    (same : ∀ v : Fin n → T.Tag, ∀ q : Points n, Good (fun i => time (q i)) →
      T.correlation (some x) v q = T.correlation (some y) v q) :
    T.correlation (some x) l p = T.correlation (some y) l p := by
  let π := Tuple.sort (fun i => time (p i))
  let q : Points n := WithLp.toLp 2 (p.ofLp ∘ π)
  have hq : q ∈ WilsonFamily.separated n := (show Function.Injective p.ofLp from hp).comp π.injective
  have h0 : raiseTimes q 0 = q := by ext i j; simp [raiseTimes,advance]
  have lim : Tendsto (raiseTimes q) (𝓝[>] 0) (𝓝 q) := by
    have h : Continuous (raiseTimes q) := by
      unfold raiseTimes advance
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      apply continuous_const.add
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro j
      by_cases hj : j = timeAxis <;> simp [hj] <;> fun_prop
    simpa only [h0] using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have result (z : T.Character) := ((r.smooth (some z) (l ∘ π)).continuousOn.continuousAt
    ((WilsonFamily.separated n).isOpen.mem_nhds hq)).tendsto.comp lim
  rw [← r.permutation _ _ _ hp π,← r.permutation (some y) _ _ hp π]
  apply tendsto_nhds_unique (result x)
  apply (result y).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (same _ _ (raiseGood q (fun i => pos (π i)) (Tuple.monotone_sort (fun i => time (p i))) ht)).symm

theorem catalogueSeparates (r : T.Reconstructed) (P : Phases T)
    (ad : D.AdjointOn T) (law : Law D T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0) :
    Function.Injective (fun x => fun w : Samples a b U rationalSites (basisTokens r) =>
      signature T x (w.word ha).w) := by
  intro x y eq
  have same (n) (l : Fin n → T.Tag) (q : Points n) (hg : Good (fun i => time (q i))) :
      T.correlation (some x) l q = T.correlation (some y) l q := by
    rw [strictVacuum (P.source x) l q hg,strictVacuum (P.source y) l q hg]
    apply agreeChains (P.source x) (P.source y) r ad ha hb op hp zero _ _ _ hg
    intro w
    unfold agrees
    rw [← sampleVacuum (P.source x),← sampleVacuum (P.source y)]
    exact congrFun eq w
  apply positiveSeparate r law
  funext w
  unfold signature ObservablePhases.read
  apply breakTies r _ _ _ _ (same _)
  · change Function.Injective (fun i : Fin w.w.val.length => (w.w.val.get i).1)
    intro i j e
    let i' : Fin (w.w.val.map Prod.fst).length := ⟨i.val,by simp⟩
    let j' : Fin (w.w.val.map Prod.fst).length := ⟨j.val,by simp⟩
    have he : (w.w.val.map Prod.fst).get i' = (w.w.val.map Prod.fst).get j' := by
      simpa [i',j',List.get_eq_getElem] using e
    have hh := congrArg Fin.val (List.nodup_iff_injective_get.mp w.w.property he)
    exact Fin.ext hh
  · intro i
    exact w.positive _ (List.mem_map_of_mem (List.get_mem _ i))
#print axioms catalogueSeparates
end SpectralTransfer
