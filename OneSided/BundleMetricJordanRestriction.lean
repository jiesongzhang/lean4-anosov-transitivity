module

public import OneSided.BundleMetricJordanSplit

/-!
# Exact stable distortion for an induced linear map

The condition number in a stable tangent fiber agrees with that of
the restriction of the lift. In particular there is no need to take
a nontrivial supremum over the base.
-/

@[expose] public section
noncomputable section
open Manifold Function Set Filter Topology Bundle
open scoped ContDiff
namespace OneSided.FlatTorus

variable {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace X] [ChartedSpace W X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,W) x)]
    {f : X ≃ₜ X} {L : W ≃L[ℝ] W} {S U : Submodule ℝ W}

local notation "I" => 𝓘(ℝ,W)

def stableFrame (A : AnosovSplitting I f (fiber S) (fiber U))
    (hn : ∀ x : X, ∀ v : TangentSpace I x, ‖v‖ = ‖tangentSpaceCastModel I x v‖)
    (x : X) : stableSpace I f x ≃ₗᵢ[ℝ] S := by
  let e := tangentSpaceCastModel I x
  have mem (v : stableSpace I f x) : e v.val ∈ S :=
    mem_fiber.mp ((A.stable_eq x).symm ▸ v.property)
  let P : stableSpace I f x →ₗᵢ[ℝ] S :=
    { toLinearMap := (e.toLinearEquiv.toLinearMap.comp
        (stableSpace I f x).subtype).codRestrict S mem
      norm_map' := fun v => (hn x v.val).symm }
  refine LinearIsometryEquiv.ofSurjective P ?_
  intro v
  have hv : e.symm v ∈ stableSpace I f x := by
    rw [← A.stable_eq,mem_fiber]
    exact (e.apply_symm_apply v.val).symm ▸ v.property
  exact ⟨⟨_,hv⟩,Subtype.ext (e.apply_symm_apply v.val)⟩

theorem stableFrame_apply (A : AnosovSplitting I f (fiber S) (fiber U))
    (hn : ∀ x : X, ∀ v : TangentSpace I x, ‖v‖ = ‖tangentSpaceCastModel I x v‖)
    (x : X) (v : stableSpace I f x) :
    (stableFrame A hn x v).val = tangentSpaceCastModel I x v.val := rfl

namespace TranslationAtlas

variable [AddCommGroup X] {q : W → X} (Q : TranslationAtlas q)
    (h : Semiconj q L f)
    (hn : ∀ x : X, ∀ v : TangentSpace 𝓘(ℝ,W) x, ‖v‖ = ‖tangentSpaceCastModel 𝓘(ℝ,W) x v‖)
    (A : AnosovSplitting 𝓘(ℝ,W) f (fiber S) (fiber U))
    (hS : ∀ n : ℕ, S.map ((L ^ n : W ≃L[ℝ] W) : W →ₗ[ℝ] W) = S)
    (hf : MDifferentiable 𝓘(ℝ,W) 𝓘(ℝ,W) f) (hi : MDifferentiable 𝓘(ℝ,W) 𝓘(ℝ,W) f.symm)

include Q h hn A hS hf hi

theorem condition (n : ℕ) (x : X) :
    FiberCocycle.condition (stableSpace.restriction hf hi n x) =
      FiberCocycle.condition ((L^n).ofSubmodules S S (hS n)) := by
  let P := stableFrame A hn
  rw [← FiberCocycle.inFrames_distortion (P x) (P (f^[n] x))]
  change distortion _ = distortion _
  apply congrArg distortion
  ext v
  let w := (P x).symm v
  change (P (f^[n] x) (stableSpace.restriction hf hi n x w)).val = (L^n) v.val
  have he : tangentSpaceCastModel I x w.val = v.val :=
    congrArg Subtype.val ((P x).apply_symm_apply v)
  unfold P
  rw [stableFrame_apply,stableSpace.restriction_apply,Q.tangent_pow h,he]

theorem Ks (n : ℕ) :
    stableSpace.Ks hf hi n = FiberCocycle.condition ((L^n).ofSubmodules S S (hS n)) := by
  simp only [stableSpace.Ks,Q.condition h hn A hS hf hi,ciSup_const]

end TranslationAtlas
end OneSided.FlatTorus


