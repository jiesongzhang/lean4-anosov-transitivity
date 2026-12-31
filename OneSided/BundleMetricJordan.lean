module

public import OneSided.BundleMetricJordanRestriction
public import OneSided.BundleMetricJordanFlat

/-!
# Flat quotient realization of a hyperbolic linear map

The smooth structure, the metric, both smoothness proofs, the tangent
formula, the hyperbolic splitting and the exact finite-time condition
numbers are constructed from a linear splitting on the cover.
-/

@[expose] public section
open Manifold Bundle Function
open scoped ContDiff
namespace OneSided.FlatTorus

variable {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace X] [AddCommGroup X]
    {q : W → X} {L : W ≃L[ℝ] W} {f : X ≃ₜ X} {S U : Submodule ℝ W}
local notation "I" => 𝓘(ℝ,W)

set_option backward.isDefEq.respectTransparency false in
theorem realize (ha : ∀ u v, q (u+v) = q u + q v)
    (hs : Surjective q) (hl : IsLocalHomeomorph q) (h : Semiconj q L f)
    (hp : IsCompl S U)
    (hS : ∀ n : ℕ, S.map ((L ^ n : W ≃L[ℝ] W) : W →ₗ[ℝ] W) = S)
    (hU : ∀ n : ℕ, U.map ((L ^ n : W ≃L[ℝ] W) : W →ₗ[ℝ] W) = U)
    (hb : LiftBounds L S U) :
    ∃ (_ : ChartedSpace W X) (_ : IsManifold I ∞ X)
      (_ : RiemannianBundle (fun x : X => TangentSpace I x))
      (_ : IsContinuousRiemannianBundle W (fun x : X => TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ W (fun x : X => TangentSpace I x))
      (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm),
      AnosovSplitting I f (fiber S) (fiber U) ∧
      (∀ x : X, Module.finrank ℝ (fiber S x) = Module.finrank ℝ S) ∧
      (∀ n : ℕ, ∀ x : X, ∀ v : TangentSpace I x,
        tangentSpaceCastModel I (f^[n] x) (mfderiv I I (f^[n]) x v) =
          (L^n) (tangentSpaceCastModel I x v)) ∧
      ∀ n : ℕ, stableSpace.Ks (hf.mdifferentiable (by norm_num))
        (hi.mdifferentiable (by norm_num)) n =
          FiberCocycle.condition ((L^n).ofSubmodules S S (hS n)) := by
  obtain ⟨C,Q⟩ := translation_charts ha hs hl
  let _ := Q.manifold
  let _ := Q.flat
  have hc : IsContinuousRiemannianBundle W (fun x : X => TangentSpace I x) := by
    let _ : RiemannianBundle (fun x : X => TangentSpace I x) :=
      ⟨Q.metric.toContinuousRiemannianMetric.toRiemannianMetric⟩
    infer_instance
  have hd : IsContMDiffRiemannianBundle I ∞ W (fun x : X => TangentSpace I x) := by
    let _ : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨Q.metric.toRiemannianMetric⟩
    infer_instance
  have hf : ContMDiff I I 2 f := (Q.forward h).of_le (by simp)
  have hi : ContMDiff I I 2 f.symm := (Q.backward h).of_le (by simp)
  have hn : ∀ (x : X) (v : TangentSpace I x), ‖v‖ = ‖tangentSpaceCastModel I x v‖ :=
    Q.norm_cast
  have A := Q.splitting h hn hp (invariant_of_map hS) (invariant_of_map hU) hb
  exact ⟨C,Q.manifold,Q.flat,hc,hd,hf,hi,A,fiber_rank S,Q.tangent_pow h,
    Q.Ks h hn A hS (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))⟩

end OneSided.FlatTorus

