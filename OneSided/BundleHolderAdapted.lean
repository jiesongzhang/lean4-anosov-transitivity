module

public import OneSided.BundleHolderRank

/-!
# Adapted orthonormal Hölder frames from hyperbolicity

The same two model spaces work at every point. The isometry used for
the stable row can be chosen separately for each neighborhood, and
extended arbitrarily outside it.
-/

@[expose] public section
open Manifold Bundle Filter Topology
namespace OneSided.AnosovSplitting
open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [PreconnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

private theorem diff_of_dist {X : Type*} [NormedAddCommGroup X] {v w : X} {K : ℝ}
    (h : dist v w ≤ K) : ‖v-w‖ ≤ K := by rwa [dist_eq_norm] at h

include A hf hi

omit [PreconnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem holder_and_adapted_of_equiv {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (eqv : ∀ y, Nonempty (E ≃ₗᵢ[ℝ] S y) ∧ Nonempty (V ≃ₗᵢ[ℝ] U y)) :
    HolderFrames S U E V ∧ LocalAdaptedFrames S U E V := by
  classical
  constructor
  · intro x
    obtain ⟨⟨s⟩,⟨u⟩⟩ := eqv x
    obtain ⟨Q,⟨K,α,hK,hα,hα',hd⟩,hQ⟩ := BundleHolder.frame A hf hi s u
    let T (y : M) := (write I x y).comp (Q y : (E × V) →L[ℝ] W)
    let e (y : M) : S y ≃ₗᵢ[ℝ] E :=
      if h : FrameAt (S y) (U y) (T y) then h.left.symm else (eqv y).1.some.symm
    refine ⟨e,Q,K,α,hK,hα,hα',?_,?_⟩
    · filter_upwards [hQ] with y hy z
      rw [show e y = hy.left.symm from dite_eq_left hy]
      exact hy.residual z
    · filter_upwards [hd] with t ht
      exact diff_of_dist ht
  · intro x
    obtain ⟨⟨s⟩,⟨u⟩⟩ := eqv x
    obtain ⟨Q,hq,hQ⟩ := BundleHolder.frame A hf hi s u
    refine ⟨Q,?_⟩
    filter_upwards [hQ,hq.eventually] with y hy hc
    exact ⟨hc.continuousAt,hy.stable,hy.unstable,hy.normS,hy.normU⟩

theorem holder_and_adapted (p : M) :
    HolderFrames S U (S p) (U p) ∧ LocalAdaptedFrames S U (S p) (U p) :=
  A.holder_and_adapted_of_equiv hf hi (A.axis_isometries hf hi p)

end OneSided.AnosovSplitting

