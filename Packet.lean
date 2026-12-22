import Window

noncomputable section
open MeasureTheory YangMills YangMills.Wilson Filter Topology
namespace SpectralTransfer

def Moment (μ : Measure Spacetime) (F : ℝ → ℝ) (m : Spacetime → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Integrable (fun p => heat t p * m p) μ ∧
    F t = ∫ p, heat t p * m p ∂μ

theorem packetMoment {μ : Measure Spacetime} {r : ℝ} (hr : 0 ≤ r)
    (δ : ℝ) (k : ℕ) {F : ℝ → ℝ} {m : Spacetime → ℝ} (hf : Moment μ F m) :
    Moment μ (packet r δ k F) (fun p => gain r δ k p * m p) := by
  induction k generalizing F m with
  | zero =>
    intro t ht
    obtain ⟨hi,he⟩ := hf _ (add_nonneg ht hr)
    have aux : (fun p => heat t p * (gain r δ 0 p * m p)) =
        fun p => Real.exp (r*δ) * (heat (t+r) p * m p) := by
      funext p
      have eg : gain r δ 0 p = Real.exp (r*δ) * heat r p := by
        unfold gain heat
        rw [boost,← Real.exp_add]
        congr 1
        ring
      rw [eg,heatAdd]
      ring
    rw [aux]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,packet,he]
  | succ k ih =>
    intro t ht
    obtain ⟨hi,he⟩ := ih (ih hf) t ht
    obtain ⟨hi',he'⟩ := hf t ht
    have aux : (fun p => heat t p * (gain r δ (k+1) p * m p)) =
        fun p => 2 * (heat t p * (gain r δ k p * (gain r δ k p * m p))) -
          heat t p * m p := by
      funext p
      unfold gain
      rw [boost]
      ring
    rw [aux]
    refine ⟨(hi.const_mul _).sub hi',?_⟩
    rw [integral_sub (hi.const_mul _) hi',integral_const_mul,packet,he,he']

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {R : Maxwell.Reference G} {D : WilsonData R C} {ι : Type}
    {P : Reconstruction.Phases T} {A : ι → PositiveWord C} {h δ : ℝ}

theorem scaleReading {f : Option T.Character → ℝ} (c : ℝ) (hf : Reading T f) :
    Reading T (fun x => c*f x) := by
  induction hf with
  | atom a p hp z =>
    simpa only [mul_assoc,Complex.re_ofReal_mul] using Reading.atom (T := T) a p hp ((c:ℂ)*z)
  | add _ _ hu hv =>
    simp only [mul_add]
    exact .add hu hv

theorem packetReading {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) (k : ℕ)
    {F : Option T.Character → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Reading T (fun x => F x t)) (t : ℝ) (ht : 0 ≤ t) :
    Reading T (fun x => packet r δ k (F x) t) := by
  induction k generalizing F t with
  | zero => exact scaleReading _ (hf _ (add_nonneg ht hr))
  | succ k ih =>
    have g := ih (F := fun x => packet r δ k (F x)) (ih hf) t ht
    simpa only [packet,neg_one_mul,sub_eq_add_neg] using
      Reading.add (scaleReading 2 g) (scaleReading (-1) (hf t ht))

def tested (r δ : ℝ) (k : ℕ) (F : ℝ → ℝ) := packet r δ k (packet r δ k F)

theorem testedReading {r : ℝ} (hr : 0 ≤ r) (δ : ℝ) (k : ℕ)
    {F : Option T.Character → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Reading T (fun x => F x t)) (t : ℝ) (ht : 0 ≤ t) :
    Reading T (fun x => tested r δ k (F x) t) :=
  packetReading hr δ k (F := fun x => packet r δ k (F x))
    (packetReading hr δ k hf) t ht

theorem integratedPacket {μ : Measure Spacetime} {t u d c δ : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hc : 0 < c) (k : ℕ) (big : c^2*t ≤ 2^k*d)
    {F : ℝ → ℝ} {m : Spacetime → ℝ} (hf : Moment μ F m) (hm : ∀ p, 0 ≤ m p) :
    c*(F (t+u) - Real.exp (-δ*t)*F u) ≤
      tested (d/2^k) δ k F t - Real.exp (-δ*t)*tested (d/2^k) δ k F 0 + 2*F 0 := by
  have hr : 0 ≤ d/2^k := by positivity
  have hq := packetMoment hr δ k (packetMoment hr δ k hf)
  let b := Real.exp (-δ*t)
  let W (p) := gain (d/2^k) δ k p * (gain (d/2^k) δ k p * m p)
  have h1 := (hf (t+u) (add_nonneg ht.le hu)).1
  have h2 := (hf u hu).1
  have h3 := (hq t ht.le).1
  have h4 := (hq 0 le_rfl).1
  have h5 := (hf 0 le_rfl).1
  have h6 : Integrable (fun p => heat t p * W p - b*(heat 0 p * W p)) μ :=
    h3.sub (h4.const_mul b)
  have h7 : Integrable (fun p => heat (t+u) p*m p - b*(heat u p*m p)) μ :=
    h1.sub (h2.const_mul b)
  unfold tested
  rw [(hf _ (add_nonneg ht.le hu)).2, (hf _ hu).2, (hq _ ht.le).2, (hq _ le_rfl).2,
    (hf _ le_rfl).2,← integral_const_mul b,← integral_sub h1 (h2.const_mul b),
    ← integral_const_mul c,← integral_const_mul b,← integral_sub h3 (h4.const_mul b),
    ← integral_const_mul (2:ℝ),← integral_add h6 (h5.const_mul _)]
  apply integral_mono (h7.const_mul _) (h6.add (h5.const_mul _))
  intro p
  have e := mul_le_mul_of_nonneg_right (packetPoint ht hu hd hδ hc k big p) (hm p)
  simp only [Pi.add_apply,heatAdd,show heat 0 p = 1 by simp [heat],W,b]
  linarith only [e]
#print axioms integratedPacket
end SpectralTransfer
