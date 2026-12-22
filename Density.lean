import RealFit
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}
open YangMills.Wilson
variable {R : Maxwell.Reference G} {D : WilsonData R C} {a b : ℝ} {U : Set Spacetime}

def samplesV (A : WightmanTheory H T.labels) (r : T.Reconstructed)
    (ha : 0 ≤ a) (b : ℝ) (U : Set Spacetime)
    (w : Samples a b U rationalSites (basisTokens r)) :=
  sharp A (pointsOf T (w.word ha))

theorem sharpTotal (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (u : H.carrier) (ann : ∀ w, inner ℂ u (samplesV A r ha b U w) = 0) : u = 0 := by
  have all (n) (l : Fin n → T.labels.carrier) (q : Points n) (h) (hh : Good h) :
      inner ℂ u (sharp A (chain T l q h)) = 0 := by
    rw [← inner_zero_left (𝕜 := ℂ) (sharp A (chain T l q h))]
    apply agreeChains S S r ad ha hb op hp zero _ l q hh
    intro w
    exact (ann w).trans (inner_zero_left _).symm
  have hfit (n) (l : Fin n → T.labels.carrier) (q : Points n) (σ : Width) (h) (hh : Good h) :
      inner ℂ u (fitVector A l h q σ) = 0 := by
    rw [fitAverage S l hh,average,← integral_inner (avgInt S l hh q σ)]
    simp only [inner_smul_right,all n l _ h hh,mul_zero,integral_zero]
  have hphys (n) (l : Fin n → T.labels.carrier) (f) : inner ℂ u (physical A l f) = 0 := by
    apply gaussApprox S l f u
    intro σ q
    have lim := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
      (fitLimit S l q σ (height n))
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact (hfit _ _ _ _ _ ⟨fun i => mul_pos ht' ((heightGood n).pos i),
      fun _ _ hij => mul_lt_mul_of_pos_left ((heightGood n).mono hij) ht'⟩).symm
  let J := innerSL ℂ u
  have w1 := S.axioms.w1.domain
  have sub : A.fields.domain ≤ J.ker := by
    rw [w1.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have e := hphys w.length (fun i => (w.get i).1) (fun i => (w.get i).2)
    simp only [physical,Prod.mk.eta,List.ofFn_get] at e
    exact e
  have result : u ∈ J.ker := closure_minimal (fun _ h => sub h) J.isClosed_ker (w1.denseDomain u)
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp result

theorem catalogueDense (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0) :
    (Submodule.span ℂ (Set.range (samplesV A r ha b U))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  rw [Submodule.orthogonal_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  exact (sharpTotal S r ad ha hb op hp zero u
    (fun w => Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self w)) hu))
#print axioms sharpTotal
#print axioms catalogueDense
end SpectralTransfer
