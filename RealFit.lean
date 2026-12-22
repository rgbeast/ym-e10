import Modulation
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace SpectralTransfer
set_option maxHeartbeats 220000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n m : ℕ} {r : ℝ} {h : Fin n → ℝ}

theorem fitZero (A : WightmanTheory H T.labels) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) : fitVector A l 0 p σ = physical A l (realPacket σ p) := by
  rw [fitPhysical]
  have eq : (fun i => site σ (p i) 0 Complex.I) = realPacket σ p := by
    funext i
    ext1 y
    change _ * Complex.exp (gaussianPhase (rate σ) (p i) (pureTime 0) Complex.I y) =
      _ * Complex.exp (gaussianPhase (rate σ) (p i) (pureTime 0) 0 y)
    have z : pureTime 0 = 0 := by ext i; simp [pureTime]
    simp [z,gaussianPhase]
  exact congrArg (physical A l) eq

theorem shiftedGaussian (σ : Width) (p : Points n) (h : Fin n → ℝ) (t : ℝ) :
    Hierarchy.tensorTest (fun i => site σ (p i) (t*h i) Complex.I) =
    ⇑(((((σ.val:ℂ)^4)⁻¹)^n) • gaussianTest (ratePos σ) p (slide h 1) (t*Complex.I)) := by
  funext x
  simp only [smul_apply,smul_eq_mul,gaussianTensor,Hierarchy.tensorTest]
  have eq (i) : site σ (p i) (t*h i) Complex.I (x i) =
      (((σ.val:ℂ)^4)⁻¹) * gaussianTest (ratePos σ) (p i) (slide h 1 i) (t*Complex.I) (x i) := by
    have ev : pureTime (t*h i) = t • slide h 1 i := by
      ext j; by_cases hj : j = timeAxis <;> simp [pureTime,slide,hj]
    change _ * Complex.exp (gaussianPhase _ _ _ _ _) = _ * Complex.exp (gaussianPhase _ _ _ _ _)
    rw [ev]
    congr 2
    simp only [gaussianPhase,real_inner_smul_left,Complex.ofReal_mul,norm_smul,← Complex.ofReal_pow,
      mul_pow,Real.norm_eq_abs,sq_abs]
    push_cast
    ring
  simp only [eq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem fitPairCont (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) (g h : Fin n → ℝ) :
    Continuous (fun t : ℝ => inner ℂ (fitVector A l (fun i => t*g i) p σ)
      (fitVector A l (fun i => t*h i) p σ)) := by
  let L := twin A.adjointLabel l l
  let d := twin Neg.neg g h
  let v := pack p p
  let F (t : ℝ) := ((((σ.val:ℂ)^4)⁻¹)^(n+n)) • gaussianTest (ratePos σ) v (slide d 1) (t*Complex.I)
  have co : Continuous F := (modulatedCont (ratePos σ) v (slide d 1)).const_smul ((((σ.val:ℂ)^4)⁻¹)^(n+n))
  apply ((S.surface _ L).continuous.comp co).congr
  intro t
  rw [Function.comp_apply,fitPhysical,fitPhysical,← vacuumTwin S]
  let s := fun i => site σ (p i) (t*g i) Complex.I
  let w := fun i => site σ (p i) (t*h i) Complex.I
  obtain ⟨G,hG,e⟩ := S.tensor _ L (twin conjugateTest s w)
  have eq : twin conjugateTest s w = fun i => site σ (v i) (t*d i) Complex.I := by
    funext i
    cases i using Fin.addCases <;> simp [s,w,v,d,turnSite]
  have key : G = F t := by
    ext1 x
    rw [hG,eq,shiftedGaussian]
  rw [← key,e]

theorem fitLimit (S : PhaseSource T x H A) (l : Fin n → T.labels.carrier)
    (p : Points n) (σ : Width) (h : Fin n → ℝ) :
    Tendsto (fun t : ℝ => fitVector A l (fun i => t*h i) p σ)
      (𝓝[>] 0) (𝓝 (physical A l (realPacket σ p))) := by
  rw [← fitZero]
  apply gramTendsto (H := H)
  · simpa only [zero_mul,Pi.zero_def] using
      ((fitPairCont S l p σ h h).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  simpa only [zero_mul,mul_zero,Pi.zero_def] using
    ((fitPairCont S l p σ 0 h).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
#print axioms fitLimit
end SpectralTransfer
