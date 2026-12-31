module

public import OneSided.BundleHolderAlphaColumns
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Constancy of both ranks

Each point has an adapted frame modeled on its own pair of summands.
These local isometries make the isometry types constant on a connected
base. No parallelizability of either bundle is asserted.
-/

@[expose] public section
open Manifold Bundle Filter Topology Function
namespace OneSided.BundleHolder
open AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : ∀ y, IsCompl (S y) (U y)) (hp : ∀ y, LocalHolder (projector h y) y)

include h hp

theorem local_axis_isometries (x : M) :
    ∀ᶠ y in 𝓝 x, Nonempty (S x ≃ₗᵢ[ℝ] S y) ∧ Nonempty (U x ≃ₗᵢ[ℝ] U y) := by
  obtain ⟨Q,_,h⟩ := frame_of_projector h (hp x)
    (LinearIsometryEquiv.refl ℝ (S x)) (LinearIsometryEquiv.refl ℝ (U x))
  exact h.mono fun _ hy => ⟨⟨hy.left⟩,⟨hy.right⟩⟩

variable [PreconnectedSpace M]

theorem axis_isometries (p y : M) :
    Nonempty (S p ≃ₗᵢ[ℝ] S y) ∧ Nonempty (U p ≃ₗᵢ[ℝ] U y) := by
  let R (x : M) := Nonempty (S p ≃ₗᵢ[ℝ] S x) ∧ Nonempty (U p ≃ₗᵢ[ℝ] U x)
  have hR : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [local_axis_isometries h hp x] with z hz
    obtain ⟨⟨s⟩,⟨u⟩⟩ := hz
    apply propext
    constructor
    · rintro ⟨⟨a⟩,⟨b⟩⟩
      exact ⟨⟨a.trans s.symm⟩,⟨b.trans u.symm⟩⟩
    · rintro ⟨⟨a⟩,⟨b⟩⟩
      exact ⟨⟨a.trans s⟩,⟨b.trans u⟩⟩
  change R y
  rw [hR.apply_eq_of_preconnectedSpace y p]
  exact ⟨⟨LinearIsometryEquiv.refl ℝ _⟩,⟨LinearIsometryEquiv.refl ℝ _⟩⟩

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
    obtain ⟨Q,⟨K,α,hK,hα,hα',hd⟩,hQ⟩ := frame_of_projector h (hp x) s u
    let T (y : M) := (write I x y).comp (Q y : (E × V) →L[ℝ] W)
    let e (y : M) : S y ≃ₗᵢ[ℝ] E :=
      if h : FrameAt (S y) (U y) (T y) then h.left.symm else (eqv y).1.some.symm
    refine ⟨e,Q,K,α,hK,hα,hα',?_,?_⟩
    · filter_upwards [hQ] with y hy z
      rw [show e y = hy.left.symm from dite_eq_left hy]
      exact hy.residual z
    · filter_upwards [hd] with t ht
      rwa [dist_eq_norm] at ht
  · intro x
    obtain ⟨⟨s⟩,⟨u⟩⟩ := eqv x
    obtain ⟨Q,hq,hQ⟩ := frame_of_projector h (hp x) s u
    refine ⟨Q,?_⟩
    filter_upwards [hQ,hq.eventually] with y hy hc
    exact ⟨hc.continuousAt,hy.stable,hy.unstable,hy.normS,hy.normU⟩

theorem holder_and_adapted (p : M) :
    HolderFrames S U (S p) (U p) ∧ LocalAdaptedFrames S U (S p) (U p) :=
  holder_and_adapted_of_equiv h hp (axis_isometries h hp p)


end OneSided.BundleHolder
