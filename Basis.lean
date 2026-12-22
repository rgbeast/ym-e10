import Catalogue
noncomputable section
open YangMills YangMills.Reconstruction YangMills.Wilson Filter Topology
namespace SpectralTransfer
set_option maxHeartbeats 85000
variable {G : GaugeGroup} {C : WilsonFamily G} {T : Hierarchy C}
    {a b δ τ : ℝ} {U : Set Spacetime} {R : Maxwell.Reference G} {D : WilsonData R C}

def rationalSites : Set Spacetime :=
  Set.range fun u : Axis → ℚ => WithLp.toLp 2 (fun i => (u i:ℝ))

instance rationalCountable : Countable rationalSites := by
  exact (Set.countable_range (fun u : Axis → ℚ => (WithLp.toLp 2 (fun i => (u i:ℝ)) : Spacetime))).to_subtype

theorem rationalDense : Dense rationalSites := by
  have hd : DenseRange (@WithLp.toLp 2 (Axis → ℝ)) :=
    (show Function.Surjective (@WithLp.toLp 2 (Axis → ℝ)) from
      fun x => ⟨x.ofLp,rfl⟩).denseRange
  have h : DenseRange (fun q : Axis → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Axis => fun a : ℚ => (a : ℝ))
      (fun _ => Rat.denseRange_cast)
  exact hd.comp h (PiLp.continuous_toLp 2 _)

abbrev BasisIndex (T : Hierarchy C) :=
  Σ d : ℕ, Fin (Module.finrank ℂ (T.Field d))

def chooseToken (r : T.Reconstructed) (i : BasisIndex T) : C.Token :=
  Function.surjInv r.represents ⟨i.1,Module.finBasis ℂ (T.Field i.1) i.2⟩

def basisTokens (r : T.Reconstructed) := Set.range (chooseToken r)

instance basisCountable (r : T.Reconstructed) : Countable (basisTokens r) := by
  exact (Set.countable_range (chooseToken r)).to_subtype

theorem tokenSpan (r : T.Reconstructed) :
    Submodule.span ℂ (WilsonData.physicalLabel T '' basisTokens r) = ⊤ := by
  let M := Submodule.span ℂ (WilsonData.physicalLabel T '' basisTokens r)
  apply top_unique
  intro l _
  obtain ⟨⟨d,v⟩,rfl⟩ := r.covers l
  have h : Submodule.span ℂ (Set.range (Module.finBasis ℂ (T.Field d))) ≤
      M.comap (T.toLabel d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨chooseToken r ⟨d,i⟩,Set.mem_range_self _,?_⟩
    unfold WilsonData.physicalLabel chooseToken
    rw [Function.surjInv_eq r.represents]
  rw [Module.Basis.span_eq] at h
  exact h (show v ∈ (⊤ : Submodule ℂ (T.Field d)) from trivial)

theorem continuumSamples {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    (c : ContinuumLimit D values volumes T) (ha : 0 ≤ a) (hb : a < b)
    (op : IsOpen U) {p : Spacetime} (hp : p ∈ U) (zero : time p = 0)
    (ht : 0 < τ)
    (mix : MixedDecayBound T D (catalogue ha b U rationalSites (basisTokens c.reconstruction)) τ δ) :
    SelectedPhaseDecayBound T.theory δ := by
  obtain ⟨P⟩ := c.vacuumSectors
  exact sampleTransfer c.reconstruction P c.adjoints ha hb op hp zero rationalDense
    (tokenSpan c.reconstruction) ht mix

#print axioms rationalDense
#print axioms tokenSpan
#print axioms continuumSamples
end SpectralTransfer
