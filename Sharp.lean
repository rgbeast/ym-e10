import Narrow
noncomputable section
open MeasureTheory YangMills YangMills.Reconstruction Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {H : HilbertSpace}

theorem gramCauchy {u : ℕ → H.carrier} {c : ℂ}
    (h : Tendsto (fun n : ℕ × ℕ => inner ℂ (u n.1) (u n.2)) atTop (𝓝 c)) :
    CauchySeq u := by
  have diag : Tendsto (fun n => inner ℂ (u n) (u n)) atTop (𝓝 c) :=
    h.comp (show Tendsto (fun n : ℕ => (n,n)) atTop atTop by
      rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMk tendsto_id)
  have ha : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hb : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have dr := Complex.continuous_re.continuousAt.tendsto.comp diag
  have cr := Complex.continuous_re.continuousAt.tendsto.comp h
  have e := (((dr.comp ha).sub (cr.const_mul 2)).add (dr.comp hb))
  rw [show c.re - 2*c.re+c.re = 0 by ring] at e
  have lim : Tendsto (fun n : ℕ × ℕ => ‖u n.1-u n.2‖^2) atTop (𝓝 0) := by
    refine e.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa [dist_eq_norm] using lim.sqrt

variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {A : WightmanTheory H T.labels}

structure Letter (T : Hierarchy C) where
  l : T.labels.carrier
  y : Spacetime
  h : ℝ

def turn (A : WightmanTheory H T.labels) (a : Letter T) : Letter T :=
  ⟨A.adjointLabel a.l,a.y,-a.h⟩

def smearLetter (r : Width) (a : Letter T) :=
  (a.l,site r a.y a.h Complex.I)

def regular (A : WightmanTheory H T.labels) (w : List (Letter T)) (r : Width) :=
  (A.fields.vector (w.map (smearLetter r))).1

def gramList (A : WightmanTheory H T.labels) (v w : List (Letter T)) :=
  v.reverse.map (turn A) ++ w

def ordered (w : List (Letter T)) := w.Pairwise fun a b => a.h < b.h
def above (w : List (Letter T)) := ordered w ∧ ∀ a ∈ w, 0 < a.h

def value (S : PhaseSource T x H A) (w : List (Letter T)) :=
  lineWave S (fun i => (w.get i).l) (fun i => (w.get i).h)
    Complex.I (WithLp.toLp 2 (fun i => (w.get i).y))

theorem turnSite (r : Width) (y : Spacetime) (h : ℝ) :
    conjugateTest (site r y h Complex.I) = site r y (-h) Complex.I := by
  ext1 p
  change starRingEnd ℂ ((((r.val:ℂ)^4)⁻¹) * Complex.exp
    (gaussianPhase (rate r) y (pureTime h) Complex.I p)) =
    (((r.val:ℂ)^4)⁻¹) * Complex.exp (gaussianPhase (rate r) y (pureTime (-h)) Complex.I p)
  have e : pureTime (-h) = -pureTime h := by ext i; by_cases hi : i = timeAxis <;> simp [pureTime,hi]
  simp [e,gaussianPhase,← Complex.exp_conj,inner_neg_left,show starRingEnd ℂ 2 = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

theorem gramOrder {v w : List (Letter T)} (hv : above v) (hw : above w) :
    ordered (gramList A v w) := by
  rw [ordered,gramList,List.pairwise_append,List.pairwise_map,List.pairwise_reverse]
  refine ⟨hv.1.imp (by intro a b hab; exact neg_lt_neg hab),hw.1,?_⟩
  intro a ha b hb
  obtain ⟨a,ha2,rfl⟩ := List.mem_map.mp ha
  exact lt_trans (neg_neg_of_pos (hv.2 a (List.mem_reverse.mp ha2))) (hw.2 b hb)

theorem adjointMove (S : PhaseSource T x H A) (v : List (Letter T)) (r : Width)
    (w : List (T.labels.carrier × TestFunction)) :
    inner ℂ (regular A v r) (A.fields.vector w).1 =
    inner ℂ A.fields.vacuum.1
      (A.fields.vector ((v.reverse.map (turn A)).map (smearLetter r) ++ w)).1 := by
  induction v generalizing w with
  | nil => simp [regular,FieldSystem.vector]
  | cons a v ih =>
    simp only [regular,List.map_cons,smearLetter,FieldSystem.vector] at *
    rw [S.axioms.w1.adjoint,turnSite]
    simpa [turn,smearLetter,FieldSystem.vector,List.append_assoc] using
      ih ((A.adjointLabel a.l,site r a.y (-a.h) Complex.I)::w)
end SpectralTransfer
