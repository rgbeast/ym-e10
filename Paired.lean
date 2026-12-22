import Levy
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
set_option maxHeartbeats 55000
set_option maxRecDepth 800
variable {n : ℕ}

def twin {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β) :
    Fin (n+n) → β := Fin.append (fun i => f (v i.rev)) w

@[simp] theorem twinLeft {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (i.castAdd n) = f (v i.rev) := Fin.append_left _ _ _
@[simp] theorem twinRight {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (Fin.natAdd n i) = w i := Fin.append_right _ _ _

theorem twinList {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β) :
    List.ofFn (twin f v w) = (List.ofFn v).reverse.map f ++ List.ofFn w := by
  rw [twin,List.ofFn_fin_append]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [List.getElem_reverse]
  congr 2
  apply Fin.ext
  simp [Fin.val_rev]; omega

@[simp] theorem twinAdd {α β : Type} (f : α → β) (v : Fin n → α) (w : Fin n → β)
    (i : Fin n) : twin f v w (i.addNat n) = w i := by
  rw [show i.addNat n = Fin.natAdd n i by ext; simp [Nat.add_comm],twinRight]

def pack (p q : Points n) : Points (n+n) := WithLp.toLp 2 (twin id p.ofLp q.ofLp)

@[simp] theorem packLeft (p q : Points n) (i : Fin n) :
    pack p q (i.castAdd n) = p i.rev := twinLeft id p.ofLp q.ofLp i
@[simp] theorem packRight (p q : Points n) (i : Fin n) :
    pack p q (Fin.natAdd n i) = q i := twinRight id p.ofLp q.ofLp i

@[simp] theorem packAdd (p q : Points n) (i : Fin n) :
    pack p q (i.addNat n) = q i := by
  rw [show i.addNat n = Fin.natAdd n i by ext; simp [Nat.add_comm],packRight]

def packed (n : ℕ) : WithLp 2 (Points n × Points n) ≃ₗᵢ[ℝ] Points (n+n) where
  toFun u := pack u.fst u.snd
  invFun p := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n => p (i.rev.castAdd n)),
    WithLp.toLp 2 (fun i : Fin n => p (Fin.natAdd n i)))
  left_inv u := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;> ext i <;> simp
  right_inv p := by
    ext i
    cases i using Fin.addCases <;> simp
  map_add' a b := by
    ext i
    cases i using Fin.addCases <;> simp
  map_smul' c a := by
    ext i
    cases i using Fin.addCases <;> simp
  norm_map' u := by
    have s {m : ℕ} (p : Points m) : ‖p‖^2 = ∑ i, ‖p i‖^2 := by
      simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pack u.fst u.snd‖^2 = ‖u‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,s (pack _ _),s u.fst,s u.snd,Fin.sum_univ_add]
    simp only [packLeft,packRight]
    apply congrArg (· + ∑ i, ‖u.snd i‖^2)
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

theorem packPreserving (n : ℕ) :
    MeasurePreserving (fun u : Points n × Points n => pack u.1 u.2) volume volume :=
  (packed n).measurePreserving.comp (WithLp.volume_preserving_toLp (Points n) (Points n))

theorem packIntegral (f : Points (n+n) → ℂ) (hf : Integrable f) :
    (∫ p, f p) = ∫ p : Points n, ∫ q : Points n, f (pack p q) := by
  have he := packPreserving n
  rw [← he.map_eq] at hf ⊢
  rw [integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    he.measurable.aemeasurable).mp hf)

theorem tensorPair (f g : Fin n → TestFunction) (p q : Points n) :
    Hierarchy.tensorTest (twin conjugateTest f g) (pack p q) =
      starRingEnd ℂ (Hierarchy.tensorTest f p) * Hierarchy.tensorTest g q := by
  unfold Hierarchy.tensorTest
  rw [Fin.prod_univ_add,map_prod]
  simp only [packLeft,packRight,twinLeft,twinRight]
  congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
#print axioms packIntegral
end SpectralTransfer
