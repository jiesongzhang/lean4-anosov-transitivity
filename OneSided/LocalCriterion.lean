module

public import OneSided.DiskTransitivity
public import OneSided.PatchRealization
public import OneSided.LeafMeasureSum

/-!
# A transitivity criterion with no input indexed by repellers

All tests below are on the two intrinsic atlases of a positive power.
The analytic hypothesis quantifies over arbitrary rescaled disks whether
or not a proper repeller exists. Basin clearance enters only when
applying that hypothesis inside the proof.
-/

@[expose] public section

open Function Set Metric MeasureTheory
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [Nontrivial M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {C : Cocycle (⇑f) E}

namespace DiskScales

/-- A test on each individual disk and subdisk, with no global topological
hypothesis. The map can be extended outside its closed subdisk. -/
def SmoothTests (S : DiskScales C A U) : Prop :=
  ∀ a : RescaledPatch S, Nonempty a.Realization

variable (S : DiskScales C A U) (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)

noncomputable def estimates (ok : S.SmoothTests) (P : Repeller (power f N)) :
    DiskEstimates C A U P (S.charts hb D J P) where
  rectangle := S.rect
  boxes := show 1 + 1 / S.rect.stepSize ≤ max 1 S.budget from
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  growth := S.U_le
  jac := S.jacobian hb D J P
  profile := S.profile hb D J P
  ε := S.ε
  pos := S.ε_pos
  tail := le_rfl
  delta := S.δ_window
  patch := by
    intro y v r j F hr hr' _ hF k hk x hx hgap n u hu hsub hfit
    let a : RescaledPatch S := ⟨y,v,r,j,F,hr,hr',hF,k,hk,x,hx,n,u,hu,hsub,hfit⟩
    obtain ⟨W⟩ := ok a
    exact ⟨W.patch hb D J (P := P) hgap⟩

noncomputable def system (S : DiskScales C A U) (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ) (ok : S.SmoothTests) :
    DiskSystem C A U hb where
  charts := S.measured hb D J
  estimates := S.estimates hb D J ok

include D J hb in
theorem transitive (ok : S.SmoothTests) (h : C.Equation11) : Transitive f :=
  (S.system hb D J ok).transitive h

include hb in
/-- A single canonical bracket area bound and the leafwise measure
tests suffice. No absolute continuity statement for long slides is needed. -/
theorem transitive_of_leaf_volumes (V : LeafVolumes A) (hV : S.rect.AreaBound V.total)
    (ok : S.SmoothTests) (h : C.Equation11) : Transitive f :=
  S.transitive hb V.diskMeasure hV.localHolonomy ok h

end DiskScales
end OneSided
