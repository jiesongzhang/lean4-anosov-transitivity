module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.Basic

/-!
# The statement of Theorem A, using only Mathlib

The base has its topology, with no chosen metric. Both derivative norms
are calculated directly by domain restriction. The quotient is described
by a surjective covering map with orbit fibres. Thus the manifold itself
is the orbit space and the dynamics descends at time one.
-/

@[expose] public section
open Manifold Bundle Filter Topology Function Matrix
open scoped ContDiff

namespace OneSided

/-- One-sided subexponential distortion implies topological mixing
and the classification by a hyperbolic toral automorphism modulo a free
finite affine action. The contracting complex roots have a common norm. -/
def ManifoldStatement : Prop :=
  ∀ {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (f : M ≃ₘ^2⟮I, I⟯ M) (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)),
    (∀ x, IsCompl (S x) (U x)) →
    (∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x)) →
    (∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x)) →
    (∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (n : ℕ) (x : M),
      (∀ v ∈ S x, ‖mfderiv I I (f^[n]) x v‖ ≤ C * q^n * ‖v‖) ∧
      (∀ v ∈ U x, ‖v‖ ≤ C * q^n * ‖mfderiv I I (f^[n]) x v‖)) →
    (∀ x, 2 ≤ Module.finrank ℝ (S x)) →
    Tendsto (fun n : ℕ => Real.log (⨆ x : M,
      ‖(mfderiv I I (f^[n]) x).comp (S x).subtypeL‖ *
      ‖(mfderiv I I (f.symm^[n]) (f^[n] x)).comp (S (f^[n] x)).subtypeL‖) /
        (n : ℝ)) atTop (𝓝 0) →
    (∀ O P : Set M, IsOpen O → O.Nonempty → IsOpen P → P.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ O, f^[n] x ∈ P) ∧
    (let m := Module.finrank ℝ W
     let proj : (Fin m → ℝ) → UnitAddTorus (Fin m) := fun v i ↦ (v i : UnitAddCircle)
     ∃ (Δ : Type) (_ : Group Δ) (ρ : Δ →* (UnitAddTorus (Fin m) ≃ₜ UnitAddTorus (Fin m)))
       (B : (Matrix (Fin m) (Fin m) ℤ)ˣ) (r : ℝ)
       (T : UnitAddTorus (Fin m) ≃ₜ UnitAddTorus (Fin m)) (p : UnitAddTorus (Fin m) → M),
       Finite Δ ∧ (∀ a t, ρ a t = t → a = 1) ∧
       (∀ a, ∃ L : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ), ∀ v, ρ a (proj v) = proj (L v)) ∧
       0 < r ∧ r < 1 ∧
       (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) ∧
       (∀ x : M, let χ := B.val.charpoly.map (Int.castRingHom ℂ);
                  (χ.roots.filter (fun z => ‖z‖ < 1)).card = Module.finrank ℝ (S x) ∧
                  (χ.roots.filter (fun z => 1 < ‖z‖)).card = Module.finrank ℝ (U x)) ∧
       (∀ v, T (proj v) = proj (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
       IsCoveringMap p ∧ Surjective p ∧
       (∀ x, Nat.card {t // p t = x} = Nat.card Δ) ∧
       (∀ s t, p s = p t ↔ ∃ a, ρ a t = s) ∧
       (∀ t, p (T t) = f (p t)))

end OneSided
