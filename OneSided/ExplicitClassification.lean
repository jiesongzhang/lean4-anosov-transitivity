module

public import OneSided.ClosedClassification
public import OneSided.PointwiseUniform
public import OneSided.SuppliedRestriction

/-!
# Expanded forms of the classification

Expose the exact operator-norm test on S, both open sets in the mixing
condition, a matrix in GL(n, ℤ), its ordinary characteristic polynomial,
the affine action, the descended map and the time-one conjugacy.
-/

@[expose] public section
open Manifold Bundle Filter Topology Matrix
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))

include A hf hi dimS

theorem theoremA_of_liminf
    (hl : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (A.stableRestriction
        (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) n x)) / n)
          atTop = 0) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  simp only [A.condition_eq_stableSpace] at hl
  exact A.theoremA hf hi dimS (A.equation11_of_pointwise_liminf hf hi hl)

theorem theoremA_explicit
    (rate : Tendsto (fun n : ℕ => Real.log (⨆ x,
      let L := A.stableRestriction (hf.mdifferentiable (by norm_num))
        (hi.mdifferentiable (by norm_num)) n x
      ‖L.toContinuousLinearMap‖ * ‖L.symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ O P : Set M, IsOpen O → O.Nonempty → IsOpen P → P.Nonempty →
      ∀ᶠ n : ℕ in atTop, ∃ x ∈ O, f^[n] x ∈ P) ∧
    (let n := Module.finrank ℝ W
     ∃ (Δ : Type) (_ : Group Δ) (ρ : Δ →* (StandardTorus n ≃ₜ StandardTorus n))
       (B : (Matrix (Fin n) (Fin n) ℤ)ˣ) (r : ℝ)
       (T : StandardTorus n ≃ₜ StandardTorus n) (g : Orbit.Space ρ ≃ₜ Orbit.Space ρ)
       (h : M ≃ₜ Orbit.Space ρ) (q : StandardTorus n → M),
       Finite Δ ∧ (∀ a t, ρ a t = t → a = 1) ∧
       (∀ a, ∃ L : RealCoords n ≃ᵃ[ℝ] RealCoords n, ∀ v, ρ a (modOne v) = modOne (L v)) ∧
       0 < r ∧ r < 1 ∧
       (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) ∧
       (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
       (∀ t, g (Orbit.mk ρ t) = Orbit.mk ρ (T t)) ∧
       (∀ x, h (f x) = g (h x)) ∧
       IsCoveringMap q ∧ Function.Surjective q ∧
       (∀ x, Nat.card {t // q t = x} = Nat.card Δ) ∧
       (∀ t, h (q t) = Orbit.mk ρ t) ∧ (∀ t, q (T t) = f (q t))) := by
  have hrate := (A.stableEquation11_iff (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num))).mp rate
  obtain ⟨hm,Δ,_,r,h0,h1,⟨C⟩⟩ := A.theoremA hf hi dimS hrate
  obtain ⟨B,hT,hz⟩ := C.integer_spectrum
  exact ⟨hm,Δ,inferInstance,C.action,B,r,C.toral,C.model,C.conj,C.project,C.finite,C.free,
    C.affine,h0,h1,hz,hT,C.descends,C.conjugacy,C.isCovering,C.surjective,C.degree,
    fun t ↦ C.conj.apply_symm_apply (Orbit.mk C.action t),C.intertwines⟩

end OneSided.AnosovSplitting
