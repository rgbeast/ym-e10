import PointVector
import Mathlib.Analysis.Complex.LocallyUniformLimit
noncomputable section
open YangMills Filter Topology
open scoped InnerProductSpace Uniformity
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {H : HilbertSpace}

/-- Convergence of the diagonal and one column implies strong convergence. -/
theorem gramTendsto {α : Type} {f : Filter α} {u : α → H.carrier} {v : H.carrier}
    (diag : Tendsto (fun a => inner ℂ (u a) (u a)) f (𝓝 (inner ℂ v v)))
    (col : Tendsto (fun a => inner ℂ v (u a)) f (𝓝 (inner ℂ v v))) :
    Tendsto u f (𝓝 v) := by
  have dr := Complex.continuous_re.continuousAt.tendsto.comp diag
  have cr := Complex.continuous_re.continuousAt.tendsto.comp col
  have e := ((tendsto_const_nhds (f := f) (x := (inner ℂ v v).re)).sub
    (cr.const_mul 2)).add dr
  rw [show (inner ℂ v v).re - 2*(inner ℂ v v).re + (inner ℂ v v).re = 0 by ring] at e
  have lim : Tendsto (fun a => ‖v-u a‖^2) f (𝓝 0) := by
    refine e.congr' (Eventually.of_forall fun a => ?_)
    dsimp only [Function.comp_apply]
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev v] using lim.sqrt

/-- Weak holomorphy on the ambient space from the Gram kernel alone. -/
theorem weakAnalytic {U : Set ℂ} (ho : IsOpen U) (V : ℂ → H.carrier)
    (diag : ContinuousOn (fun z => inner ℂ (V z) (V z)) U)
    (cols : ∀ a ∈ U, DifferentiableOn ℂ (fun z => inner ℂ (V a) (V z)) U)
    (w : H.carrier) : AnalyticOnNhd ℂ (fun z => inner ℂ w (V z)) U := by
  have hv : ∀ z ∈ U, ContinuousAt V z := by
    intro z hz
    exact gramTendsto (H := H) (diag.continuousAt (ho.mem_nhds hz))
      ((cols z hz).continuousOn.continuousAt (ho.mem_nhds hz))
  let M := Submodule.span ℂ (V '' U)
  obtain ⟨p,hp,hw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := M.topologicalClosure) w
  have col (u : H.carrier) (hu : u ∈ M) :
      DifferentiableOn ℂ (fun z => inner ℂ u (V z)) U := by
    induction hu using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      exact cols b hb
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [inner_add_left]
      exact ha.add hb
    | smul c a _ ha =>
      simp only [inner_smul_left]
      exact ha.const_mul _
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (M : Set H.carrier) from hp)
  have hloc : TendstoLocallyUniformlyOn (fun i z => inner ℂ (u i) (V z))
      (fun z => inner ℂ p (V z)) atTop U := by
    rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hl : Tendsto (fun q : ℕ × ℂ => V q.2) (atTop ×ˢ 𝓝 z) (𝓝 (V z)) :=
      (hv z hz).tendsto.comp tendsto_snd
    exact (((tendsto_const_nhds (x := p)).inner (𝕜 := ℂ) hl).prodMk_nhds
      ((lim.comp tendsto_fst).inner (𝕜 := ℂ) hl)).mono_right (nhds_le_uniformity _)
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (hloc.differentiableOn (Eventually.of_forall fun i => col _ (hu i)) ho).congr
  intro z hz
  have hmem : V z ∈ M.topologicalClosure :=
    M.le_topologicalClosure (Submodule.subset_span (Set.mem_image_of_mem _ hz))
  have h := Submodule.inner_left_of_mem_orthogonal hmem hw
  rw [inner_sub_left] at h
  exact sub_eq_zero.mp h
#print axioms weakAnalytic
end SpectralTransfer
