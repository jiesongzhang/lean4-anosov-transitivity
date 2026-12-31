module

public import OneSided.SpectrumBridgeVirtualLiminf
public import OneSided.SpectrumBridgeTorusGroup

/-!
# Exact fundamental-group criterion for the toral conclusion

Under the one-sided analytic hypotheses the existence of a finite
torus quotient model is equivalent to virtual commutativity of the
fundamental group at any one basepoint. In this equivalence the torus
has the full dimension of the manifold.
-/

@[expose] public section
open Manifold Bundle Function
namespace OneSided
open ProductCover SpectrumBridge.Integer

namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

variable [Nontrivial M]

theorem torus_iff_virtually_abelian
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) (x : M) :
    (∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B := by
  constructor
  · rintro ⟨Δ,_,r,_,_,⟨C⟩⟩
    obtain ⟨B,_,hf',hc,-⟩ := C.fundamental x
    exact ⟨B,hf',hc⟩
  · rintro ⟨B,_,_⟩
    obtain ⟨_,n,Δ,hΔ,r,hr,hr',⟨C⟩⟩ :=
      A.classification_of_virtually_abelian hf hi adapt smooth param G x B rate
    refine ⟨Δ,hΔ,r,hr,hr',?_⟩
    rw [← C.dimension I]
    exact ⟨C⟩

end AnosovSplitting
end OneSided
