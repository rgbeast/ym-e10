import Envelope
noncomputable section
open MeasureTheory Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def offset (f : SchwartzMap E ℂ) (y : E) : SchwartzMap E ℂ where
  toFun x := f (x-y)
  smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
  decay' k n := by
    obtain ⟨C,_,hc⟩ := rapidBound f k n
    exact ⟨C*(1+‖y‖)^k,fun x => by rw [iteratedFDeriv_comp_sub]; exact hc x y⟩

@[simp] theorem offsetApply (f : SchwartzMap E ℂ) (y x : E) : offset f y x = f (x-y) := rfl
@[simp] theorem offsetZero (f : SchwartzMap E ℂ) : offset f 0 = f := by ext; simp

theorem offsetCont [FiniteDimensional ℝ E] (f : SchwartzMap E ℂ) : Continuous (offset f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε he
  obtain ⟨C,hc,le⟩ := rapidBound f (k+1) n
  let M := C * (1+(‖p‖+1))^(k+1)
  let R := (2*M)/(ε/2)
  let F := iteratedFDeriv ℝ n f
  let G := fun y x : E => ‖x‖^k * ‖F (x-y) - F (x-p)‖
  have co : Continuous F := (f.smooth n).continuous_iteratedFDeriv le_rfl
  have ev : ∀ᶠ y in 𝓝 p, ∀ x ∈ Metric.closedBall (0:E) R, G y x < ε/2 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    have cont : Continuous (fun q : E × E => G q.1 q.2) := by unfold G; fun_prop
    exact cont.continuousAt (gt_mem_nhds (by simp [G,he]))
  filter_upwards [ev,continuous_norm.continuousAt (gt_mem_nhds (lt_add_one ‖p‖))] with y hy h
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos he).le
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((offset f y : E → ℂ) - (offset f p : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((offset f y).smooth _).contDiffAt ((offset f p).smooth _).contDiffAt]
  have e (q : E) : iteratedFDeriv ℝ n (offset f q) x = F (x-q) :=
    iteratedFDeriv_comp_sub _ _ _
  rw [e,e]
  by_cases hx : ‖x‖ ≤ R
  · exact (hy x (by simpa using hx)).le
  have aux (z : E) (hz : ‖z‖ ≤ ‖p‖+1) : ‖x‖^(k+1) * ‖F (x-z)‖ ≤ M :=
    (le x z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) hc)
  have big : 2*M < ‖x‖*(ε/2) := (div_lt_iff₀ (half_pos he)).mp (lt_of_not_ge hx)
  have pos : 0 < ‖x‖ := lt_of_le_of_lt (by unfold R M; positivity) (lt_of_not_ge hx)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,← pow_succ']
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
  rw [mul_add]
  exact (add_le_add (aux y h.le) (aux p (lt_add_one _).le)).trans (by linarith)
#print axioms offsetCont
end SpectralTransfer
