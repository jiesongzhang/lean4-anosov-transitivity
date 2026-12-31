module

public import OneSided.BundleHolderConstruct
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Constancy of both ranks

Each point has an adapted frame modeled on its own pair of summands.
These local isometries make the isometry types constant on a connected
base. No parallelizability of either bundle is asserted.
-/

@[expose] public section
open Manifold Bundle Filter Topology Function
namespace OneSided.AnosovSplitting
open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

include A hf hi

theorem local_axis_isometries (x : M) :
    ∀ᶠ y in 𝓝 x, Nonempty (S x ≃ₗᵢ[ℝ] S y) ∧ Nonempty (U x ≃ₗᵢ[ℝ] U y) := by
  obtain ⟨Q,_,h⟩ := BundleHolder.frame A hf hi
    (LinearIsometryEquiv.refl ℝ (S x)) (LinearIsometryEquiv.refl ℝ (U x))
  exact h.mono fun _ hy => ⟨⟨hy.left⟩,⟨hy.right⟩⟩

variable [PreconnectedSpace M]

theorem axis_isometries (p y : M) :
    Nonempty (S p ≃ₗᵢ[ℝ] S y) ∧ Nonempty (U p ≃ₗᵢ[ℝ] U y) := by
  let R (x : M) := Nonempty (S p ≃ₗᵢ[ℝ] S x) ∧ Nonempty (U p ≃ₗᵢ[ℝ] U x)
  have hR : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [A.local_axis_isometries hf hi x] with z hz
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

theorem constant_ranks (p y : M) :
    Module.finrank ℝ (S p) = Module.finrank ℝ (S y) ∧
    Module.finrank ℝ (U p) = Module.finrank ℝ (U y) := by
  obtain ⟨⟨s⟩,⟨u⟩⟩ := A.axis_isometries hf hi p y
  exact ⟨s.toLinearEquiv.finrank_eq,u.toLinearEquiv.finrank_eq⟩

end OneSided.AnosovSplitting

