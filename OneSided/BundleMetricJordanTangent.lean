module

public import OneSided.BundleMetricJordanDerivative
public import OneSided.AnosovSplitting

/-!
# Constant tangent subspaces in translation coordinates

Both the derivative along an orbit and the subspace over a point
are described in the same model vector space.
-/

@[expose] public section
noncomputable section
open Manifold Function Set Filter Topology Bundle
open scoped ContDiff
namespace OneSided.FlatTorus

variable {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MetricSpace X] [ChartedSpace W X]
local notation "I" => 𝓘(ℝ,W)

/-- The subspace represented by a fixed subspace in every tangent chart. -/
def fiber (S : Submodule ℝ W) (x : X) : Submodule ℝ (TangentSpace I x) :=
  S.comap (tangentSpaceCastModel I x).toLinearEquiv.toLinearMap

theorem mem_fiber {S : Submodule ℝ W} {x : X} {v : TangentSpace I x} :
    v ∈ fiber S x ↔ tangentSpaceCastModel I x v ∈ S := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
theorem fiber_compl {S U : Submodule ℝ W} (hs : IsCompl S U) (x : X) :
    IsCompl (fiber S x) (fiber U x) := hs

set_option backward.isDefEq.respectTransparency false in
theorem fiber_rank (S : Submodule ℝ W) (x : X) :
    Module.finrank ℝ (fiber S x) = Module.finrank ℝ S := rfl

theorem pow_iterate (L : W ≃L[ℝ] W) (n : ℕ) (v : W) :
    (L^n) v = L^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',iterate_succ_apply',← ih]
    rfl

namespace TranslationAtlas

variable [AddCommGroup X] {q : W → X} (Q : TranslationAtlas q)
    {f : X ≃ₜ X} {L : W ≃L[ℝ] W} (h : Semiconj q L f)

include Q h

theorem forward : ContMDiff I I ∞ f :=
  Q.smooth (L := L.toContinuousLinearMap) h f.continuous

theorem backward : ContMDiff I I ∞ f.symm :=
  Q.smooth (L := L.symm.toContinuousLinearMap)
    (h.inverses_right L.apply_symm_apply f.symm_apply_apply) f.symm.continuous

theorem tangent (x : X) (v : TangentSpace I x) :
    tangentSpaceCastModel I (f x) (mfderiv I I f x v) = L (tangentSpaceCastModel I x v) := by
  rw [Q.derivative (L := L.toContinuousLinearMap) h f.continuous]
  rfl

theorem tangent_pow (n : ℕ) (x : X) (v : TangentSpace I x) :
    tangentSpaceCastModel I (f^[n] x) (mfderiv I I (f^[n]) x v) =
      (L^n) (tangentSpaceCastModel I x v) := by
  have hn : Semiconj q ((L^n).toContinuousLinearMap) (f^[n]) := by
    intro w
    change q ((L^n) w) = _
    rw [pow_iterate,h.iterate_right n w]
  rw [Q.derivative hn (f.continuous.iterate n)]
  rfl

end TranslationAtlas
end OneSided.FlatTorus

