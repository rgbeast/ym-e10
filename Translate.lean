import PointVector
noncomputable section
open YangMills YangMills.Reconstruction Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 180000
set_option maxRecDepth 650
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {x : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}

def move (b : Spacetime) (a : Letter T) : Letter T := {a with y := a.y + b}

theorem moveAbove {v : List (Letter T)} (hv : above v) (b : Spacetime) :
    above (v.map (move b)) := by
  constructor
  · rw [ordered,List.pairwise_map]
    exact hv.1
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact hv.2 c hc

theorem pullSite (A : WightmanTheory H T.labels) (r : Width) (a : Letter T) (b : Spacetime) :
    A.poincare.onTests (A.poincare.pureTranslation b) (site r a.y a.h Complex.I) =
      site r (a.y + b) a.h Complex.I := by
  ext1 p
  rw [A.poincare.pullback,(A.poincare.translationCoordinates b).1,
    (A.poincare.translationCoordinates b).2,inv_one]
  change _ * Complex.exp (gaussianPhase _ a.y _ _ (p-b)) =
    _ * Complex.exp (gaussianPhase _ (a.y+b) _ _ p)
  rw [gaussianPhase,gaussianPhase,sub_sub,add_comm b]

theorem covariance (S : PhaseSource T x H A) (w : List (Letter T)) (b : Spacetime) (r : Width) :
    A.translations.operator b (regular A w r) = regular A (w.map (move b)) r := by
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact S.axioms.w2.vacuumInvariant _
  | cons a w ih =>
    simp only [regular,List.map_cons,smearLetter,FieldSystem.vector] at *
    rw [S.axioms.w2.fieldCovariance,S.translations,pullSite]
    have he : (⟨_,S.axioms.w2.domainInvariant (A.poincare.pureTranslation b)
      (A.fields.vector (w.map (smearLetter r))).2⟩ : A.fields.domain) =
      A.fields.vector ((w.map (move b)).map (smearLetter r)) := Subtype.ext ih
    rw [he]
    rfl

theorem sharpMove (S : PhaseSource T x H A) {w : List (Letter T)}
    (hw : above w) (b : Spacetime) :
    sharp A (w.map (move b)) = A.translations.operator b (sharp A w) := by
  apply tendsto_nhds_unique (sharpLimit S (moveAbove hw b))
  exact (((A.translations.operator b).continuous.continuousAt.tendsto).comp
    (sharpLimit S hw)).congr' (Eventually.of_forall fun n => covariance S w b _)
#print axioms sharpMove
end SpectralTransfer
