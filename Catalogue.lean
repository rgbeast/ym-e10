import Sites
noncomputable section
open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 85000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {a b δ τ : ℝ} {U Y : Set Spacetime} {K : Set C.Token}
    {R : Maxwell.Reference G} {D : WilsonData R C}

def Samples (a b : ℝ) (U Y : Set Spacetime) (K : Set C.Token) :=
  {w : Σ n : ℕ, Fin n → (Y × K) // Fits a b U (fun i => (w.2 i).1.val)}

instance samplesCountable [Countable Y] [Countable K] : Countable (Samples a b U Y K) := by
  unfold Samples; infer_instance

namespace Samples
variable (u : Samples a b U Y K)
def sites := fun i => (u.val.2 i).1.val
def tokens := fun i => (u.val.2 i).2.val
def word (ha : 0 ≤ a) : PositiveWord C where
  w := ⟨List.ofFn (fun i => (u.sites i,u.tokens i)),by
    rw [List.map_ofFn,List.nodup_iff_pairwise_ne,List.pairwise_ofFn]
    intro i j hij e
    exact (u.property.mono hij).ne (congrArg time e)⟩
  positive := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ha.trans_lt (u.property.times i).1

theorem ordered (ha : 0 ≤ a) : chronological (u.word ha) := by
  apply List.pairwise_ofFn.mpr
  exact u.property.mono

theorem points (T : Hierarchy C) (ha : 0 ≤ a) :
    pointsOf T (u.word ha) = atSites T (WilsonData.physicalLabel T ∘ u.tokens) u.sites := by
  unfold pointsOf word
  rw [List.map_ofFn]
  rfl
end Samples

def catalogue (ha : 0 ≤ a) (b : ℝ) (U Y : Set Spacetime) (K : Set C.Token) :
    Samples a b U Y K → PositiveWord C := fun u => u.word ha

theorem sampleExtension (S : PhaseSource T x H A) (ha : 0 ≤ a) (op : IsOpen U)
    (dense : Dense Y)
    (tested : ∀ u : Samples a b U Y K, annihilates A δ (pointsOf T (u.word ha)))
    (k : Fin n → K) {p : Fin n → Spacetime} (hp : Fits a b U p) :
    annihilates A δ (atSites T (fun i => WilsonData.physicalLabel T (k i).val) p) := by
  choose q hq hlim using fun i => mem_closure_iff_seq_limit.mp (dense (p i))
  let w := fun j i => q i j
  have he : Tendsto w atTop (𝓝 p) := tendsto_pi_nhds.mpr hlim
  let l := fun i => WilsonData.physicalLabel T (k i).val
  let J := A.energyMomentum.projection (band δ)
  have hv := J.continuous.continuousAt.tendsto.comp
    ((sitesCont S l ha op hp).tendsto.comp he)
  apply tendsto_nhds_unique hv
  apply tendsto_const_nhds.congr'
  filter_upwards [he.eventually (fitsOpen op hp)] with j hj
  let u : Samples a b U Y K := ⟨⟨n,fun i => (⟨w j i,hq i j⟩,k i)⟩,hj⟩
  have h := tested u
  rw [Samples.points] at h
  exact h.symm

theorem samplePhase (S : PhaseSource T x H A) (r : T.Reconstructed) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (tested : ∀ u : Samples a b U Y K, annihilates A δ (pointsOf T (u.word ha))) :
    SelectedPhaseDecayBound A δ := by
  apply boxPhase S r ad ha hb op hp zero
  intro u
  let w := pointsOf T u.val.val
  have hf : flat a b w := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    exact ⟨by simp [encode,eraseTime,time],u.val.property.2 z hz⟩
  have ok : admissible a b U w := ⟨pointsAbove u.val.property.1,hf,u.property⟩
  apply allLabels S sp (v := []) (w := w) _ (by simp [inLab]) ok
  intro v hv hl
  let q := fun i => v.get i
  let y := fun i => place (q i).y (q i).h
  have mem (i) : q i ∈ v := List.get_mem _ _
  have ey (i) : eraseTime (y i) = (q i).y := by
    have e : eraseTime (place (q i).y (q i).h) = eraseTime (q i).y := by
      ext j; by_cases hj : j = timeAxis <;> simp [eraseTime,place,hj]
    exact e.trans (eraseFlat (hv.2.1 _ (mem i)).1)
  have fit : Fits a b U y := by
    constructor
    · intro i; rw [placeTime]; exact (hv.2.1 _ (mem i)).2
    · intro i; rw [ey]; exact hv.2.2 _ (mem i)
    intro i j hij
    simpa only [y,placeTime] using
      (show (q i).h < (q j).h from List.pairwise_iff_get.mp hv.1.1 i j hij)
  choose k hk he using fun i => hl (q i) (mem i)
  have e := sampleExtension S ha op dense tested (fun i => ⟨k i,hk i⟩) fit
  have key : atSites T (fun i => WilsonData.physicalLabel T (k i)) y = v := by
    unfold atSites
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get v)
    funext i
    dsimp only [placeLetter]
    rw [he,ey,placeTime]
  rw [key] at e
  exact e

theorem sampleTransfer (r : T.Reconstructed) (P : Phases T) (ad : D.AdjointOn T)
    (ha : 0 ≤ a) (hb : a < b) (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (dense : Dense Y) (sp : Submodule.span ℂ (WilsonData.physicalLabel T '' K) = ⊤)
    (ht : 0 < τ) (mix : MixedDecayBound T D (catalogue ha b U Y K) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  let L := fromWick P ad (catalogue ha b U Y K) (fun u => u.ordered ha)
  let goal (Z : Σ H : HilbertSpace, WightmanTheory H T.labels) :=
    SelectedPhaseDecayBound Z.2 δ
  change goal ⟨T.H,T.theory⟩
  rw [← P.selectedTheory]
  apply samplePhase (P.source T.selected) r ad ha hb op hp zero dense sp
  intro v
  exact (nullProjection _ (measurableBand δ) _).mp (phaseBand r L ht mix v T.selected)
#print axioms sampleTransfer
end SpectralTransfer
