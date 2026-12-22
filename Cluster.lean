import Trains
noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
open YangMills.Wilson.ObservablePhases
open scoped ComplexConjugate
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

/-- A second route. This is ordinary scalar clustering of the original
    separating family. Time differences alone do not imply this assumption. -/
def MixedCluster (T : Hierarchy C) (D : WilsonData R C) : Prop :=
  ∀ w : SeparatedWord C,
    Tendsto (fun n : ℕ => ObservablePhases.read T none
      (train D (fun _ : Fin 2 => w) (fun j => decide (j = 1)) n)) atTop
      (𝓝 ((Complex.normSq (ObservablePhases.read T none w.val) : ℝ) : ℂ))

theorem signatureMean (r : T.Reconstructed) (w : SeparatedWord C) :
    (∫ x, signature T x w ∂T.phaseMeasure) = ObservablePhases.read T none w.val := by
  unfold signature ObservablePhases.read
  apply r.mixture
  change Function.Injective (fun i : Fin w.val.length => (w.val.get i).1)
  intro i j e
  let i' : Fin (w.val.map Prod.fst).length := ⟨i.val,by simp⟩
  let j' : Fin (w.val.map Prod.fst).length := ⟨j.val,by simp⟩
  have eq : (w.val.map Prod.fst).get i' = (w.val.map Prod.fst).get j' := by
    simpa [i',j',List.get_eq_getElem] using e
  have h := congrArg Fin.val (List.nodup_iff_injective_get.mp w.property eq)
  exact Fin.ext h

theorem singleCharacter (r : T.Reconstructed) (law : Law D T) (cl : MixedCluster T D) :
    Subsingleton T.Character := by
  let _ := r.normalized
  let _ := r.fullSupport
  have constant (w : SeparatedWord C) (y : T.Character) :
      signature T y w = ObservablePhases.read T none w.val := by
    let f (x : T.Character) := signature T x w
    let a := ObservablePhases.read T none w.val
    have fc : Continuous f := continuousSignature r w
    have fi := fc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
      (HasCompactSupport.of_compactSpace _)
    have val : (∫ x, Complex.normSq (f x) ∂T.phaseMeasure) = Complex.normSq a := by
      have eq := tendsto_nhds_unique
        (law.trains 2 (fun _ => w) (fun j => decide (j = 1))) (cl w)
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simpa [Fin.prod_univ_two,Complex.star_def,Complex.mul_conj,f,a] using eq
    let g (x : T.Character) := Complex.normSq (f x - a)
    have gc : Continuous g := Complex.continuous_normSq.comp (fc.sub continuous_const)
    have gi := gc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
      (HasCompactSupport.of_compactSpace _)
    have ni : Integrable (fun y => Complex.normSq (f y)) T.phaseMeasure := (Complex.continuous_normSq.comp fc).integrable_of_hasCompactSupport
      (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
    have ci : Integrable (fun x => f x * conj a) T.phaseMeasure := fi.mul_const _
    have mean : (∫ x, f x ∂T.phaseMeasure) = a := signatureMean r w
    have zero : (∫ x, g x ∂T.phaseMeasure) = 0 := by
      simp only [g,Complex.normSq_sub]
      have h1 : Integrable (fun y => Complex.normSq (f y) + Complex.normSq a) T.phaseMeasure :=
        ni.add (integrable_const _)
      have h2 : Integrable (fun y => 2 * (f y * conj a).re) T.phaseMeasure :=
        ci.re.const_mul _
      rw [integral_sub h1 h2,
        integral_add ni (integrable_const _),integral_const_mul,show (∫ y, (f y * conj a).re ∂T.phaseMeasure) = (∫ y, f y * conj a ∂T.phaseMeasure).re from integral_re ci,
        integral_mul_const,mean,val,Complex.mul_conj,Complex.ofReal_re,
        integral_const,probReal_univ,one_smul]
      ring
    suffices g y = 0 from sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
    by_contra bad
    exact (integral_pos_of_integrable_nonneg_nonzero gc gi
      (show 0 ≤ g from fun _ => Complex.normSq_nonneg _) bad).ne' zero
  constructor
  intro x y
  apply law.separates
  exact funext fun w => (constant w x).trans (constant w y).symm

theorem clusteredTable (r : T.Reconstructed) (law : Law D T) (cl : MixedCluster T D)
    {n : ℕ} (a : Fin n → T.Tag) (p : Points n) (hp : p ∈ WilsonFamily.separated n) :
    T.correlation none a p = T.correlation (some T.selected) a p := by
  let _ := r.normalized
  let _ := singleCharacter r law cl
  rw [← r.mixture a p hp]
  have e : (fun x => T.correlation (some x) a p) =
      (fun _ : T.Character => T.correlation (some T.selected) a p) := by
    funext x
    rw [Subsingleton.elim x T.selected]
  rw [e,integral_const,probReal_univ,one_smul]
#print axioms singleCharacter
#print axioms clusteredTable
end SpectralTransfer
