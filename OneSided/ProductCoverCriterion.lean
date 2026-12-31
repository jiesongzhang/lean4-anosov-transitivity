module

public import OneSided.ProductCoverUnique

/-!
# Topological classification within the quantitative Anosov class

This statement uses the local frame hypotheses and the one-sided
distortion equation of each system. Its conclusion is expressed solely
in terms of fixed points, homeomorphisms and induced maps on fundamental
groups. There is no growth or Lie-group input.
-/

@[expose] public section
open Function Manifold Bundle
namespace OneSided

namespace ProductCover
variable {M N : Type} [MetricSpace M] [MetricSpace N]

/-- The conjugacy invariant and the realization with prescribed marking. -/
structure BasedClassification (f : M ≃ₜ M) (g : N ≃ₜ N) : Prop where
  fixed_left : ∃ x, f x = x
  fixed_right : ∃ y, g y = y
  classification : (∃ T : M ≃ₜ N, Semiconj T f g) ↔ SameFundamentalDynamics f g
  outer : ∀ {x : M} {y : N} (hx : f x = x) (hy : g y = y),
    (∃ T : M ≃ₜ N, Semiconj T f g) ↔ SameOuterDynamics hx hy
  marked : ∀ {x : M} {y : N} (hx : f x = x) (hy : g y = y)
    (i : FundamentalGroup M x ≃* FundamentalGroup N y),
    Semiconj i (basedMap f hx) (basedMap g hy) →
    ∃! T : M ≃ₜ N, ∃ hT : T x = y, Semiconj T f g ∧
      FundamentalGroup.mapOfEq (⟨T,T.continuous⟩ : C(M,N)) hT = i.toMonoidHom

variable [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
    {f : M ≃ₜ M} {g : N ≃ₜ N}

theorem HasQuantitativePower.exists_fixed (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) : ∃ x, f x = x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨X,_,p,_,hp,hc,hl,_,_,_,_,⟨F,hF⟩,_⟩ := H.shadow_cover hb x
  obtain ⟨e,he,-⟩ := H.fixed_lift hb hp hF
  exact ⟨p e,(hF e).symm.trans (congrArg p he)⟩

theorem HasQuantitativePower.based_classification (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N) :
    BasedClassification f g where
  fixed_left := H.exists_fixed hb
  fixed_right := K.exists_fixed hb'
  classification := H.fundamental_iff K hb hb'
  outer hx hy := H.outer_iff K hb hb' hx hy
  marked hx hy i := H.realize_unique K hb hb' hx hy i

end ProductCover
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


variable {W' H' N : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ W' H'}
    [MetricSpace N] [ChartedSpace H' N] [RiemannianBundle (fun x : N => TangentSpace I' x)]
    {g : N ≃ₜ N} {S' U' : ∀ x : N, Submodule ℝ (TangentSpace I' x)}
    [CompactSpace N] [ConnectedSpace N] {T' E' V' : Type} [MetricSpace T'] [CompactSpace T']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {F' : FrameAtlas N T' E' V'} (A' : AnosovSplitting I' g S' U')
    (hf' : ContMDiff I' I' 1 g) (hi' : ContMDiff I' I' 1 g.symm)
    (adapt' : F'.Adapted I' S' U') (smooth' : F'.Smooth I')
    [IsManifold I' 1 N] (param' : F'.JointParam I') (G' : F'.Horizontal g)

include A' hf' hi' adapt' smooth' param' G'

variable [FiniteDimensional ℝ W']
    [IsContinuousRiemannianBundle W' (fun x : N => TangentSpace I' x)]
    [IsRiemannianManifold I' N]


/-- The two systems may have distinct chart models, stable ranks,
ambient dimensions and chart families. -/
theorem based_classification
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    (rate' : stableSpace.Equation11 (hf'.mdifferentiable one_ne_zero)
      (hi'.mdifferentiable one_ne_zero)) : BasedClassification f g :=
  (A.quantitativePower hf hi adapt smooth param G rate).based_classification
    (A'.quantitativePower hf' hi' adapt' smooth' param' G' rate') (basis_of_model I) (basis_of_model I')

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


variable {W' H' N T' E' V' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ W' H'}
    [MetricSpace N] [ChartedSpace H' N] [MetricSpace T']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {g : N ≃ₜ N} (C' : CenteredFamily N T' E' V')
    {log' : ∀ x : N, N → TangentSpace I' x}
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V'] [CompactSpace T']
    [RiemannianBundle (fun x : N => TangentSpace I' x)] [IsManifold I' 1 N]
    [IsContinuousRiemannianBundle W' (fun x : N => TangentSpace I' x)]
    [IsRiemannianManifold I' N]
    (h' : C'.Smooth I') (hj' : C'.JointParam I') (hl' : C'.CommonLog I' log')
    [CompactSpace N] [ConnectedSpace N] [FiniteDimensional ℝ W']
    {S' U' : ∀ x : N, Submodule ℝ (TangentSpace I' x)}
    (A' : AnosovSplitting I' g S' U') (ha' : C'.Adapted I' S' U')
    (hp' : A'.ProjectedLog E' log') (hd' : C'.RegularRow I' log' g)
    (hf' : ContMDiff I' I' 1 g) (hi' : ContMDiff I' I' 1 g.symm)

include h' hj' hl' A' ha' hp' hd' hf' hi'


/-- The two systems may have distinct chart models, stable ranks,
ambient dimensions and chart families. -/
theorem based_classification
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    (rate' : stableSpace.Equation11 (hf'.mdifferentiable one_ne_zero)
      (hi'.mdifferentiable one_ne_zero)) : BasedClassification f g :=
  (C.quantitativePower h hj hl A ha hp hd hf hi rate).based_classification
    (C'.quantitativePower h' hj' hl' A' ha' hp' hd' hf' hi' rate') (basis_of_model I) (basis_of_model I')

end CenteredFamily

end OneSided
