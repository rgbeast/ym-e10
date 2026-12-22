import Sharp
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def scaleN (n : ℕ) : Width := ⟨1 / (n+1:ℝ),by positivity⟩

theorem scaleLimit : Tendsto (fun n => (scaleN n).val) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem splitList {α β : Type} (u v : List α) (f g : α → β) :
    List.ofFn (fun i : Fin (u++v).length =>
      (if i.val < u.length then f else g) ((u++v).get i)) = u.map f ++ v.map g := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_ofFn,List.get_eq_getElem]
  by_cases e : i < u.length
  · simp [e,List.getElem_append_left]
  · simp [e,List.getElem_append_right,le_of_not_gt e]

theorem gramLimit (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) :
    Tendsto (fun n : ℕ × ℕ =>
      inner ℂ (regular A v (scaleN n.1)) (regular A w (scaleN n.2)))
        atTop (𝓝 (value S (gramList A v w))) := by
  let u := v.reverse.map (turn A)
  let L := u ++ w
  let r := fun n : ℕ × ℕ => fun i : Fin L.length =>
    if i.val < u.length then scaleN n.1 else scaleN n.2
  have hr : ∀ i, Tendsto (fun n => (r n i).val) atTop (𝓝 0) := by
    intro i
    dsimp only [r]
    rw [← prod_atTop_atTop_eq]
    by_cases e : i.val < u.length
    · simp only [if_pos e]; exact scaleLimit.comp tendsto_fst
    · simp only [if_neg e]; exact scaleLimit.comp tendsto_snd
  have hh : StrictMono (fun i => (L.get i).h) :=
    fun _ _ h => List.pairwise_iff_get.mp (gramOrder (A := A) hv hw) _ _ h
  apply (narrow S (fun i => (L.get i).l) r hr
    (WithLp.toLp 2 fun i => (L.get i).y) hh).congr'
  filter_upwards with n
  unfold FieldSystem.vacuumExpectation
  rw [show inner ℂ (regular A v _) (regular A w _) = _ from
    adjointMove S v (scaleN n.1) (w.map (smearLetter (scaleN n.2)))]
  apply congrArg (fun z => inner ℂ A.fields.vacuum.1 (A.fields.vector z).1)
  rw [← splitList]
  apply congrArg List.ofFn
  funext i
  change smearLetter (r n i) (L.get i) = _
  dsimp only [r]
  split <;> rfl

def sharp (A : WightmanTheory H T.labels) (v : List (Letter T)) :=
  limUnder atTop (fun n => regular A v (scaleN n))

theorem sharpLimit (S : PhaseSource T x H A) {v : List (Letter T)} (hv : above v) :
    Tendsto (fun n => regular A v (scaleN n)) atTop (𝓝 (sharp A v)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (gramCauchy (H := H) (gramLimit S hv hv)))

theorem sharpGram (S : PhaseSource T x H A) {v w : List (Letter T)}
    (hv : above v) (hw : above w) :
    inner ℂ (sharp A v) (sharp A w) = value S (gramList A v w) := by
  have h := gramLimit S hv hw
  rw [← prod_atTop_atTop_eq] at h
  exact tendsto_nhds_unique (((sharpLimit S hv).comp tendsto_fst).inner (𝕜 := ℂ)
    ((sharpLimit S hw).comp tendsto_snd)) h

#print axioms sharpGram
end SpectralTransfer
