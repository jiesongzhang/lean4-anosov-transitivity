module

public import OneSided.BlockDerivative
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Identifying the block derivative with the manifold derivative

The two derivatives below come from different constructions. The
coordinate iterate is the finite composition of the local expressions.
The derivative of the actual map is mathlib's mfderiv. The equality
of germs identifies the two after applying the chart differential.
-/

@[expose] public section

open Manifold Filter Topology Function Bundle
open scoped ContDiff

namespace OneSided.BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)

theorem mdiff_iterate (hf : MDifferentiable I I f) (n : ℕ) :
    MDifferentiable I I (f^[n]) := by
  induction n with
  | zero => exact mdifferentiable_id
  | succ n ih => exact ih.comp hf

/-- The tangent vector represented by a pair of coordinates at x. -/
noncomputable def tangent (x : M) (v : E × V) : TangentSpace I x :=
  tangentSpaceCast I (B.φ x 0) x (mfderiv 𝓘(ℝ, E × V) I (B.φ x) 0 v)

variable {I}

theorem tangent_iterate (hf : MDifferentiable I I f)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)
    (x : M) (n : ℕ) (v : E × V) :
    mfderiv I I (f^[n]) x (B.tangent I x v) =
      B.tangent I (f^[n] x) (fderiv ℝ (B.travelMap x n) 0 v) := by
  have he : (f^[n]) ∘ B.φ x =ᶠ[𝓝 0] B.φ (f^[n] x) ∘ B.travelMap x n :=
    B.travel_germ x n
  obtain ⟨L,hL,_⟩ := B.travel_derivative x n
  have hT : HasMFDerivAt 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) (B.travelMap x n) 0 L :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hL
  have h₁ := mfderiv_comp_apply_of_eq (0 : E × V)
    (mdiff_iterate I hf n x) (hc x) (B.center x) v
  have h₂ := mfderiv_comp_apply_of_eq (0 : E × V) (hc (f^[n] x))
    hT.mdifferentiableAt (B.travel_zero x n) v
  rw [hT.mfderiv] at h₂
  rw [he.mfderiv_eq (I := 𝓘(ℝ, E × V)) (I' := I)] at h₁
  rw [hL.fderiv]
  exact h₁.symm.trans h₂

/-- Restriction to the horizontal space, with the original time index. -/
theorem tangent_horizontal (hf : MDifferentiable I I f)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)
    (x : M) (n : ℕ) (v : E) :
    mfderiv I I (f^[n]) x (B.tangent I x (v,0)) =
      B.tangent I (f^[n] x) (segment f B.stable n x v,0) := by
  obtain ⟨L,hL,hv⟩ := B.travel_derivative x n
  rw [B.tangent_iterate hf hc,hL.fderiv,hv]

end OneSided.BlockCharts
