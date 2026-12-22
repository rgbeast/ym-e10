import Box
noncomputable section
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 250000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {v w : List (Letter T)} {a b δ : ℝ} {U : Set Spacetime}

def leftAct (A : WightmanTheory H T.labels) (r : Width) :
    List (Letter T) → (A.fields.domain →ₗ[ℂ] A.fields.domain)
  | [] => LinearMap.id
  | u::v => (A.fields.field u.l (site r u.y u.h Complex.I)).comp (leftAct A r v)

theorem leftActEq (A : WightmanTheory H T.labels) (r : Width)
    (v w : List (Letter T)) :
    A.fields.vector ((v ++ w).map (smearLetter r)) =
    leftAct A r v (A.fields.vector (w.map (smearLetter r))) := by
  induction v with
  | nil => rfl
  | cons u v ih =>
    rw [List.cons_append,List.map_cons,FieldSystem.vector,ih]; rfl

def relabel (q : Letter T) (l : T.labels.carrier) : Letter T := {q with l := l}

def inSlot (A : WightmanTheory H T.labels) (v w : List (Letter T))
    (q : Letter T) (r : Width) : T.labels.carrier →ₗ[ℂ] H.carrier where
  toFun l := regular A (v ++ relabel q l :: w) r
  map_add' l k := by
    simp only [regular,leftActEq,List.map_cons,smearLetter,relabel,FieldSystem.vector,
      map_add,LinearMap.add_apply,Submodule.coe_add]
  map_smul' c l := by
    simp only [regular,leftActEq,List.map_cons,smearLetter,relabel,FieldSystem.vector,
      map_smul,LinearMap.smul_apply,Submodule.coe_smul,RingHom.id_apply]

def inLab (L : Set T.labels.carrier) (v : List (Letter T)) :=
  ∀ u ∈ v, u.l ∈ L

def admissible (a b : ℝ) (U : Set Spacetime) (v : List (Letter T)) :=
  above v ∧ flat a b v ∧ insideBox U v

theorem changeSlot {q : Letter T} (h : admissible a b U (v ++ q::w))
    (l : T.labels.carrier) : admissible a b U (v ++ relabel q l::w) := by
  simp only [admissible,above,ordered,List.pairwise_append,List.pairwise_cons,
    flat,insideBox,List.forall_mem_append,List.forall_mem_cons,relabel] at h ⊢
  exact h

theorem allLabels (S : PhaseSource T x H A) {L : Set T.labels.carrier}
    (sp : Submodule.span ℂ L = ⊤)
    (init : ∀ u, admissible a b U u → inLab L u → annihilates A δ u)
    (hv : inLab L v) (h : admissible a b U (v ++ w)) :
    annihilates A δ (v ++ w) := by
  induction w generalizing v with
  | nil => exact init _ h (by simpa using hv)
  | cons q w ih =>
    let J := A.energyMomentum.projection (band δ)
    let F := fun n => J.toLinearMap.comp (inSlot A v w q (scaleN n))
    have eq (l) : annihilates A δ (v ++ relabel q l::w) ↔
        Tendsto (fun n => F n l) atTop (𝓝 0) := by
      have lim : Tendsto (fun n => F n l) atTop (𝓝 (J (sharp A (v ++ relabel q l::w)))) :=
        J.continuous.continuousAt.tendsto.comp (sharpLimit S (changeSlot h l).1)
      exact ⟨fun e => by unfold annihilates at e; unfold J at lim; rwa [e] at lim,
        fun e => tendsto_nhds_unique lim e⟩
    apply (eq q.l).mpr
    have hm : q.l ∈ Submodule.span ℂ L := by rw [sp]; trivial
    generalize q.l = l at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      apply (eq y).mp
      have e : v ++ relabel q y::w = (v ++ [relabel q y]) ++ w := by simp
      have a' := changeSlot h y
      rw [e] at a' ⊢
      apply ih _ a'
      rw [inLab,List.forall_mem_append]
      exact ⟨hv,by simp [relabel,hy]⟩
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add,add_zero] using hy.add hz
    | smul c y _ hy => simpa only [map_smul,smul_zero] using hy.const_smul c
#print axioms allLabels
end SpectralTransfer
