module

public import OneSided.WordGrowth
public import OneSided.ProductCoverAnosov

/-!
# Finite generation and polynomial growth of π₁

This is the group-growth part of the passage from polynomial global
product to the algebraic model. The argument uses orbit coding instead
of transverse volume regularity. The higher-dimensional classification
of virtually nilpotent fundamental groups is not invoked here.
-/

@[expose] public section
open Function Set
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M] {f : M ≃ₜ M}

theorem HasQuantitativePower.growth (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M) :
    ∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d := by
  obtain ⟨L,h,cover,C,q,hC,hq,legs⟩ := H.cover hb
  obtain ⟨B,-⟩ := LocalRectangle.exists_small L.pair.forward L.pair.backward
    L.pair.fixed.shadowing zero_lt_one
  obtain ⟨K,a,hK,ha,hbound⟩ := h.fiber_count B hC hq legs
  refine ⟨⌈a⌉₊,fun x => ?_⟩
  obtain ⟨hs,hp,hc⟩ := cover x
  have := plane_locally_path L.pair.forward L.pair.backward x
  let o : Plane L.pair.forward L.pair.backward x :=
    (OrbitLeaf.center _ x,OrbitLeaf.center _ x)
  exact polynomial_of_deck o (fundamental_deck hp hs x) (deck_quotient hp hs)
    (h.lifted_nhds B o) hK ha (fun D hD => deck_count o hp (hbound o _ D hD))

end OneSided.ProductCover

open Manifold Bundle
namespace OneSided
open ProductCover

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

theorem fundamental_growth (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d :=
  (A.quantitativePower hf hi adapt smooth param G rate).growth (basis_of_model I)

end AnosovSplitting

namespace CenteredFamily

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi

theorem fundamental_growth (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d :=
  (C.quantitativePower h hj hl A ha hp hd hf hi rate).growth (basis_of_model I)

end CenteredFamily

end OneSided
