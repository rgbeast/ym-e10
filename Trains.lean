module
public import Selector
public import YangMills.Phases

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology YangMills YangMills.Wilson
open YangMills.Wilson.ObservablePhases
open scoped Classical

namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C}

theorem continuousSignature (h : T.Reconstructed) (w : SeparatedWord C) :
    Continuous (fun x => signature T x w) := by
  unfold signature ObservablePhases.read
  apply h.characterContinuity
  change Function.Injective (fun i : Fin w.val.length => (w.val.get i).1)
  intro i j he
  have hget := List.nodup_iff_injective_get.mp w.property
  let i' : Fin (w.val.map Prod.fst).length := ⟨i.val, by simp⟩
  let j' : Fin (w.val.map Prod.fst).length := ⟨j.val, by simp⟩
  have hs : (w.val.map Prod.fst).get i' = (w.val.map Prod.fst).get j' := by
    simpa [i', j', List.get_eq_getElem] using he
  have hij := congrArg Fin.val (hget hs)
  exact Fin.ext hij

variable {k : ℕ} {ι : Type} [Fintype ι]

def response (T : Hierarchy C) (w : SeparatedWord C) (a : Bool) (x : T.Character) :=
  if a then star (signature T x w) else signature T x w

def mixedTrain (T : Hierarchy C) (D : WilsonData R C)
    (w : Fin k → ι → SeparatedWord C) (a : Fin k → Bool)
    (c : Fin k → ι → ℂ) (L : ℕ) : ℂ :=
  ∑ r : Fin k → ι, (∏ j, c j (r j)) *
    ObservablePhases.read T none (train D (fun j => w j (r j)) a L)

theorem trainLimit (h : T.Reconstructed) (law : Law D T)
    (w : Fin k → ι → SeparatedWord C) (a : Fin k → Bool)
    (c : Fin k → ι → ℂ) :
    Tendsto (mixedTrain T D w a c) atTop
      (𝓝 (∫ x, ∏ j, ∑ i, c j i * response T (w j i) (a j) x ∂T.phaseMeasure)) := by
  let _ := h.normalized
  have hc (j : Fin k) (i : ι) :
      Continuous (fun x => response T (w j i) (a j) x) := by
    unfold response
    cases a j
    · exact continuousSignature h _
    · exact (continuousSignature h _).star
  let f (r : Fin k → ι) (x : T.Character) :=
    ∏ j, c j (r j) * response T (w j (r j)) (a j) x
  have hi (r : Fin k → ι) : Integrable (f r) T.phaseMeasure := by
    have cont : Continuous (f r) :=
      continuous_finsetProd _ fun j _ => continuous_const.mul (hc j (r j))
    exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (fun x => ∏ j, ∑ i, c j i * response T (w j i) (a j) x) =
      fun x => ∑ r, f r x := by
    funext x
    exact Fintype.prod_sum (fun j i => c j i * response T (w j i) (a j) x)
  rw [hexp, integral_finsetSum _ (fun r _ => hi r)]
  apply tendsto_finsetSum
  intro r _
  simp only [f, Finset.prod_mul_distrib, integral_const_mul]
  exact (law.trains k (fun j => w j (r j)) a).const_mul _
#print axioms trainLimit

/-- Any violation produces an eventually positive finite train with the indicated
    slot values. No convergence rate for the train or atom at x is required. -/
theorem trainViolation (h : T.Reconstructed) (law : Law D T)
    (f : T.Character → ℝ) (hf : Continuous f) (x : T.Character) (hx : 0 < f x) :
    ∃ e : ℝ, 0 < e ∧ ∃ n : ℕ,
    ∀ (w : Fin (2*n+1) → ι → SeparatedWord C) (a : Fin (2*n+1) → Bool)
      (c : Fin (2*n+1) → ι → ℂ) (center : Fin (2*n+1)),
    (∀ y j, (∑ i, c j i * response T (w j i) (a j) y) =
       if j = center then (f y : ℂ) else ((1 + e*f y : ℝ) : ℂ)) →
    ∀ᶠ L in atTop, 0 < (mixedTrain T D w a c L).re := by
  let _ := h.fullSupport
  let _ := h.normalized
  obtain ⟨e,he,n,hn⟩ := gateWitness T.phaseMeasure f hf x hx
  refine ⟨e,he,n,?_⟩
  intro w a c center slots
  have prodEq : (fun y => ∏ j, ∑ i, c j i * response T (w j i) (a j) y) =
      fun y => (((1 + e*f y)^(2*n) * f y : ℝ) : ℂ) := by
    funext y
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ center)]
    rw [slots y center, if_pos rfl]
    have heq : (∏ j ∈ Finset.univ.erase center, ∑ i, c j i * response T (w j i) (a j) y)
        = ∏ _j ∈ Finset.univ.erase center, ((1+e*f y : ℝ) : ℂ) := by
      exact Finset.prod_congr rfl fun j hj =>
        (slots y j).trans (if_neg (Finset.mem_erase.mp hj).1)
    rw [heq, Finset.prod_const]
    simp
  have hc := trainLimit h law w a c
  rw [prodEq, integral_complex_ofReal] at hc
  have hr := (Complex.continuous_re.tendsto _).comp hc
  exact hr.eventually (lt_mem_nhds hn)
#print axioms trainViolation

/-- The slot lists may vary across the sum. This allows the translations of
    the outer words to depend on each term of a signed form. -/
theorem trainComparison {J : Type} [Fintype J]
    (h : T.Reconstructed) (law : Law D T)
    (f : Option T.Character → ℝ) (read : Reading T f)
    (block : ∀ e : ℝ, 0 < e → ∀ n : ℕ,
      ∃ (w : J → Fin (2*n+1) → ι → SeparatedWord C)
        (a : J → Fin (2*n+1) → Bool) (c : J → Fin (2*n+1) → ι → ℂ),
      (∀ x, (∑ j, ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x) =
        (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) ∧
      (∀ᶠ L in atTop, (∑ j, mixedTrain T D (w j) (a j) (c j) L).re ≤ 0)) :
    ∀ x, f (some x) ≤ 0 := by
  let _ := h.normalized
  apply selectWilson h f read
  intro e he n
  obtain ⟨w,a,c,fac,sgn⟩ := block e he n
  let F (j : J) (x : T.Character) :=
    ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x
  have hc (j : J) (l : Fin (2*n+1)) (i : ι) :
      Continuous (fun x => response T (w j l i) (a j l) x) := by
    unfold response
    cases a j l
    · exact continuousSignature h _
    · exact (continuousSignature h _).star
  have hi (j : J) : Integrable (F j) T.phaseMeasure := by
    have hcont : Continuous (F j) := continuous_finsetProd _ fun l _ =>
      continuous_finsetSum _ fun i _ => continuous_const.mul (hc j l i)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Tendsto (fun L => ∑ j, mixedTrain T D (w j) (a j) (c j) L) atTop
      (𝓝 (∑ j, ∫ x, F j x ∂T.phaseMeasure)) :=
    tendsto_finsetSum _ (fun j _ => trainLimit h law (w j) (a j) (c j))
  have eq : (fun x => ∑ j, F j x) =
      (fun x => (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) := funext fac
  rw [← integral_finsetSum _ (fun j _ => hi j), eq, integral_complex_ofReal] at hl
  exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp hl) sgn
#print axioms trainComparison

/-- An admissible signed test. The length, number of sums, and number of
    summands in each slot may vary from test to test. -/
def CertifiedForm (D : WilsonData R C) (T : Hierarchy C)
    (f : Option T.Character → ℝ) : Prop :=
  Reading T f ∧ ∃ p q : ℕ, ∀ e : ℝ, 0 < e → ∀ n : ℕ,
    ∃ (w : Fin p → Fin (2*n+1) → Fin q → SeparatedWord C)
      (a : Fin p → Fin (2*n+1) → Bool) (c : Fin p → Fin (2*n+1) → Fin q → ℂ),
    (∀ x, (∑ j, ∏ l, ∑ i, c j l i * response T (w j l i) (a j l) x) =
      (((1+e*f (some x))^(2*n)*f (some x) : ℝ) : ℂ)) ∧
    (∀ᶠ L in atTop, (∑ j, mixedTrain T D (w j) (a j) (c j) L).re ≤ 0)

/-- Transfer a mixed bound to the physical half-time step L. The actual
    realization, finite word decompositions and totality are paper inputs.
    The same scalar b is retained on the closed domain. -/
theorem selectedTimeBound {I : Type*} (h : T.Reconstructed) (law : Law D T)
    (P : Reconstruction.Phases T)
    (L : (P.phaseTheory T.selected).1.Operator)
    (v : I → (P.phaseTheory T.selected).1.carrier) (b : ℝ)
    (f : I → Option T.Character → ℝ)
    (cert : ∀ i, CertifiedForm D T (f i))
    (realize : ∀ i, f i (some T.selected) = ‖L (v i)‖^2 - b * ‖v i‖^2)
    (u : (P.phaseTheory T.selected).1.carrier)
    (hu : u ∈ closure (Set.range v)) :
    ‖L u‖^2 ≤ b * ‖u‖^2 := by
  have closed : IsClosed {z | ‖L z‖^2 ≤ b * ‖z‖^2} :=
    isClosed_le (L.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  refine closure_minimal ?_ closed hu
  rintro _ ⟨i, rfl⟩
  obtain ⟨r,p,q,block⟩ := cert i
  have hy := trainComparison (ι := Fin q) (J := Fin p) h law (f i) r block T.selected
  rw [realize] at hy
  exact sub_nonpos.mp hy
#print axioms selectedTimeBound
end SpectralTransfer
