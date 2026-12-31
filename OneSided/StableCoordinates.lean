module

public import OneSided.StableRestriction
public import OneSided.ManifoldRate

/-!
# Exact comparison of the two distortion functions

The ambient chart derivative maps the horizontal model isometrically
onto the space of vectors contracted under the derivative of f. The
restriction of D(f^n) is therefore conjugate to the horizontal product
by two isometries, including for its inverse.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set

namespace OneSided.BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)
    (hm : B.HorizontalNorm I)
    (hs : ∀ x, Surjective (B.tangent I x))
    {K : ℝ} (hb : ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖)

/-- The differential of the moving chart restricted to the horizontal
subspace, viewed in the actual contracting tangent space. -/
noncomputable def stableIsometry (x : M) : E →ₗᵢ[ℝ] stableSpace I f x where
  toFun u := ⟨B.tangent I x (u,0),B.stable_horizontal hf hc hm x u⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    change B.tangent I x (u+v,0) = B.tangent I x (u,0) + B.tangent I x (v,0)
    rw [show (u+v,(0 : V)) = (u,0) + (v,0) by simp]
    unfold tangent
    erw [map_add,map_add]
  map_smul' := by
    intro c u
    apply Subtype.ext
    change B.tangent I x (c • u,0) = c • B.tangent I x (u,0)
    rw [show (c • u,(0 : V)) = c • (u,0) by simp]
    unfold tangent
    erw [map_smul,map_smul]
  norm_map' := hm x

noncomputable def stableCoordinates (x : M) : E ≃ₗᵢ[ℝ] stableSpace I f x :=
  LinearIsometryEquiv.ofSurjective (B.stableIsometry hf hc hm x) (by
    intro v
    have hv : v.val ∈ stableVectors I f x := v.property
    rw [B.stableVectors_eq hf hc hm hs hb x] at hv
    obtain ⟨u,hu⟩ := hv
    exact ⟨u,Subtype.ext hu⟩)

include hc hm hs hb in
theorem condition_restriction (n : ℕ) (x : M) :
    FiberCocycle.condition (stableSpace.restriction hf hi n x) =
      distortion (B.stableDerivative n x) := by
  let J := B.stableCoordinates hf hc hm hs hb
  rw [← FiberCocycle.inFrames_distortion (J x).symm (J (f^[n] x)).symm,
    B.stableDerivative_eq]
  apply congrArg distortion
  ext u
  apply (J (f^[n] x)).injective
  change J _ ((J _).symm (stableSpace.restriction hf hi n x (J x u))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  exact B.tangent_horizontal hf hc x n u

include hc hm hs hb in
theorem Ks_eq (n : ℕ) :
    stableSpace.Ks hf hi n = ⨆ x, distortion (B.stableDerivative n x) := by
  unfold stableSpace.Ks
  exact iSup_congr (B.condition_restriction hf hi hc hm hs hb n)

include hc hm hs hb in
theorem equation11_iff_stable : stableSpace.Equation11 hf hi ↔ B.ZeroRate := by
  simp only [stableSpace.Equation11,ZeroRate,B.Ks_eq hf hi hc hm hs hb]

end OneSided.BlockCharts
