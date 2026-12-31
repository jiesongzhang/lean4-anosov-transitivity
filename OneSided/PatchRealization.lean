module

public import OneSided.IntrinsicPatch
public import OneSided.RescaledPatch
public import OneSided.HausdorffDisks

/-!
# Smooth realizations of the rescaled patches

The map is prescribed only on the closed subdisk. An extension supplies
the differentiable germ at the boundary. Its derivative is normalized
using the two actual orbit products. No derivative bound for a long
slide appears in the input.
-/

@[expose] public section
open Function Metric Set Filter Topology MeasureTheory
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {C : Cocycle (⇑f) E} {S : DiskScales C A U} {P : Repeller (power f N)}

namespace RescaledPatch

/-- Use the orbit products as linear changes of variables at the two
endpoints. The full map is recovered exactly on undoing these changes. -/
theorem factors {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L R T : V ≃L[ℝ] V) {φ : V → V} (hd : HasFDerivAt φ T.toContinuousLinearMap 0) :
    ∃ u v z : V → V,
      HasFDerivAt u L.symm.toContinuousLinearMap 0 ∧
      HasFDerivAt v (L.trans (T.trans R.symm)).toContinuousLinearMap (u 0) ∧
      HasFDerivAt z R.toContinuousLinearMap (v (u 0)) ∧
      φ =ᶠ[𝓝 0] z ∘ v ∘ u := by
  refine ⟨L.symm,R.symm ∘ φ ∘ L,R,L.symm.toContinuousLinearMap.hasFDerivAt,?_,
    R.toContinuousLinearMap.hasFDerivAt,Eventually.of_forall fun x => ?_⟩
  · rw [map_zero]
    have hf : HasFDerivAt φ T.toContinuousLinearMap (L 0) := by rwa [map_zero]
    exact (R.symm.toContinuousLinearMap.hasFDerivAt.comp _ hf).comp _
      L.toContinuousLinearMap.hasFDerivAt
  · simp only [comp_apply,ContinuousLinearEquiv.apply_symm_apply]

open scoped OneSided.OrbitLeaf

variable [MeasurableSpace E] [BorelSpace E]

/-- The analytic input consists of one smooth map on a neighborhood
of the closed disk, its single-disk estimates, and a uniform bound for
the normalized derivative at the short unstable leg. -/
structure Realization (a : RescaledPatch S) where
  extension : OrbitLeaf A a.y → OrbitLeaf A ((power f N).symm^[a.k] a.v)
  agrees : EqOn extension a.out (closedBall a.x a.u)
  disk : SmoothDisk (Module.finrank ℝ E) E a.x a.u extension
  estimates : disk.Estimates S.ρ S.cost
  short : ∀ z ∈ closedBall a.x a.u,
    distortion (a.atShortLeg z (disk.T z)) ≤ S.cost ∧
    ‖(a.atShortLeg z (disk.T z)).symm.toContinuousLinearMap‖ ≤ S.cost

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [Nontrivial M]
  (hb : FixedScale A.toOrbitRates U.toOrbitRates) {μ : Measure M}
  (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)

noncomputable def Realization.patch {a : RescaledPatch S} (W : a.Realization)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates) {μ : Measure M}
    (D : DiskMeasure A μ) (J : LocalHolonomy A U μ) (hgap : a.Clear P) :
    (S.charts hb D J P).PatchData a.n a.j a.k a.F a.x a.u := by
  let G := S.charts hb D J P
  have hcost : S.cost ≤ G.A := (le_max_left _ _).trans (le_max_right _ _)
  let Q := W.disk
  let E₀ : Q.Estimates G.ρ G.A :=
    { W.estimates with constant := W.estimates.constant.trans hcost }
  have hsub := closedBall_subset_closedBall (x := a.x) (half_le_self a.radius.le)
  have hcore : (G.patch (a.index hgap)).core = W.extension '' closedBall a.x (a.u / 2) :=
    EqOn.image_eq (W.agrees.symm.mono hsub)
  have hfull : (G.patch (a.index hgap)).full = W.extension '' closedBall a.x a.u :=
    EqOn.image_eq W.agrees.symm
  have hc (w) (hw : w ∈ closedBall a.x (a.u/2)) :
      dist (a.F w) (a.F a.x) ≤ dist (W.extension w) (W.extension a.x) := by
    rw [W.agrees (hsub hw),W.agrees (mem_closedBall_self a.radius.le)]
    exact (a.index hgap).contract w a.x
  let _ : MeasurableSpace (G.patch (a.index hgap)).Y := borel _
  let _ : BorelSpace (G.patch (a.index hgap)).Y := ⟨rfl⟩
  let _ : ProperSpace (G.patch (a.index hgap)).Y :=
    OrbitLeaf.proper (A := A) (x := (power f N).symm^[a.k] a.v)
  refine SmoothDisk.toPatchData (G := G) (a := (a.index hgap)) (F := a.F) (g := W.extension)
    Q E₀ (a.source_small hgap) hcore hfull hc (fun w => (a.sourceBlock w).symm)
    (fun w => a.atShortLeg w (Q.T w)) a.targetBlock ?_ ?_
  · exact fun w hw => factors (a.sourceBlock w) (a.targetBlock w) (Q.T w)
      (Q.deriv w hw).hasFDerivAt
  · intro w hw
    obtain ⟨h₁,h₂,h₃,h₄⟩ := a.long_bounds w
    obtain ⟨h₅,h₆⟩ := W.short w hw
    exact ⟨h₁,h₅.trans hcost,h₂,h₃,h₆.trans hcost,h₄⟩

end RescaledPatch
end OneSided
