import Words

noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
open YangMills.Wilson.ObservablePhases
open scoped ComplexConjugate
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def moveWord (w : SeparatedWord C) (n : ℕ) : SeparatedWord C :=
  ⟨w.val.map fun p => (advance n p.1,p.2),by
    have inj : Function.Injective (advance n) := fun _ _ e => add_right_cancel e
    have hd := w.property.map inj
    rw [List.map_map] at hd ⊢
    exact hd⟩

def duo (u v : SeparatedWord C) (j : Fin 2) := if j = 0 then u else v
def leftStar (j : Fin 2) := decide (j = 0)

theorem moveTrain (D : WilsonData R C) (u v : SeparatedWord C) (n k : ℕ) :
    train D (duo u (moveWord v k)) leftStar n =
    train D (duo u v) leftStar (k+n) := by
  have add (p : Spacetime) :
      advance k p + EuclideanSpace.single timeAxis (n:ℝ) =
        p + EuclideanSpace.single timeAxis ((k:ℝ)+n) := by
    ext i
    by_cases hi : i = timeAxis <;> simp [advance,hi,add_assoc]
  simp [train,duo,leftStar,List.ofFn_succ,moveWord,List.map_map,Function.comp_def,add]

theorem moveMoment (law : Law D T) (u v : SeparatedWord C) (k : ℕ) :
    (∫ x, conj (signature T x u) * signature T x (moveWord v k) ∂T.phaseMeasure) =
      ∫ x, conj (signature T x u) * signature T x v ∂T.phaseMeasure := by
  have lim := (law.trains 2 (duo u v) leftStar).comp
    (show Tendsto (fun n : ℕ => k+n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id)
  have lim' := law.trains 2 (duo u (moveWord v k)) leftStar
  simp only [moveTrain] at lim'
  have eq := tendsto_nhds_unique lim' lim
  simpa [Fin.prod_univ_two,leftStar,duo,Complex.star_def] using eq

theorem moveSignature (r : T.Reconstructed) (law : Law D T)
    (w : SeparatedWord C) (k : ℕ) (x : T.Character) :
    signature T x (moveWord w k) = signature T x w := by
  let _ := r.normalized
  let _ := r.fullSupport
  let f (u : SeparatedWord C) (y : T.Character) := signature T y u
  let v := moveWord w k
  let g (y : T.Character) := f v y - f w y
  have fc (u) : Continuous (f u) := continuousSignature r _
  have gc : Continuous g := (fc v).sub (fc w)
  have ci (u z) : Integrable (fun y => star (f u y) * f z y) T.phaseMeasure := ((fc u).star.mul (fc z)).integrable_of_hasCompactSupport
    (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  have zero (u : SeparatedWord C) :
      (∫ y, star (f u y) * g y ∂T.phaseMeasure) = 0 := by
    simp only [g,mul_sub]
    rw [integral_sub (ci u v) (ci u w)]
    exact sub_eq_zero.mpr (moveMoment law u w k)
  have hi (u) : Integrable (fun y => star (f u y) * g y) T.phaseMeasure := ((fc u).star.mul gc).integrable_of_hasCompactSupport
    (μ := T.phaseMeasure) (HasCompactSupport.of_compactSpace _)
  have eq : (∫ y, Complex.normSq (g y) ∂T.phaseMeasure) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have e (y) : ((Complex.normSq (g y) : ℝ) : ℂ) =
        star (f v y) * g y - star (f w y) * g y := by
      rw [← sub_mul,← star_sub,Complex.star_def,mul_comm]
      exact (Complex.mul_conj _).symm
    simp only [e]
    rw [integral_sub (hi v) (hi w),zero,zero,sub_self,Complex.ofReal_zero]
  have nc := Complex.continuous_normSq.comp gc
  have ni := nc.integrable_of_hasCompactSupport (μ := T.phaseMeasure)
    (HasCompactSupport.of_compactSpace _)
  suffices Complex.normSq (g x) = 0 from sub_eq_zero.mp (Complex.normSq_eq_zero.mp this)
  by_contra bad
  exact (integral_pos_of_integrable_nonneg_nonzero nc ni
    (fun _ => Complex.normSq_nonneg _) bad).ne' eq

theorem positiveSeparate (r : T.Reconstructed) (law : Law D T) :
    Function.Injective (fun x => fun A : PositiveWord C => signature T x A.w) := by
  intro x y e
  apply law.separates
  funext w
  have good : ∀ᶠ k : ℕ in atTop, ∀ p ∈ w.val.map Prod.fst, 0 < p timeAxis + k := by
    apply (Filter.eventually_all_finite (w.val.map Prod.fst).finite_toSet).mpr
    intro p _
    obtain ⟨n,hn⟩ := exists_nat_gt (-p timeAxis)
    filter_upwards [eventually_ge_atTop n] with k hk
    have le : (n:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨k,hk⟩ := good.exists
  have pos : ∀ p ∈ (moveWord w k).val.map Prod.fst, 0 < p timeAxis := by
    have key : (moveWord w k).val.map Prod.fst =
        (w.val.map Prod.fst).map (advance k) := by simp only [moveWord,List.map_map];rfl
    rw [key]
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa [advance] using hk q hq
  rw [← moveSignature r law w k x,← moveSignature r law w k y]
  exact congrFun e (⟨moveWord w k,pos⟩ : PositiveWord C)
#print axioms positiveSeparate
end SpectralTransfer
