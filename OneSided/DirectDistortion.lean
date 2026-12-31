module

public import OneSided.SuppliedRestriction
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Stable distortion computed by two ambient differentials

Restrict only the domain of each differential. The inverse is taken at
the *end* of the same segment. This expression does not need a choice of
linear equivalences or any hyperbolicity data to make sense.
-/

@[expose] public section
open Manifold Bundle Function Filter Topology
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

theorem forwardNorm (n : ℕ) (x : M) :
    ‖(A.stableRestriction hf hi n x).toContinuousLinearMap‖ =
    ‖(mfderiv I I (f^[n]) x).comp (S x).subtypeL‖ :=
  ContinuousLinearMap.opNorm_ext _ _ fun _ ↦ rfl

theorem backwardNorm (n : ℕ) (x : M) :
    ‖(A.stableRestriction hf hi n x).symm.toContinuousLinearMap‖ =
    ‖(mfderiv I I (f.symm^[n]) (f^[n] x)).comp (S (f^[n] x)).subtypeL‖ := by
  let L := A.stableRestriction hf hi n x
  apply ContinuousLinearMap.opNorm_ext
  intro w
  obtain ⟨v,rfl⟩ := L.surjective w
  change ‖L.symm (L v)‖ = ‖mfderiv I I (f.symm^[n]) (f^[n] x)
    (mfderiv I I (f^[n]) x v.val)‖
  rw [L.symm_apply_apply]
  have he : f.symm^[n] ∘ f^[n] = id := funext (power f n).left_inv
  have heq : ‖mfderiv I I (f.symm^[n] ∘ f^[n]) x v.val‖ =
      ‖mfderiv I I (f.symm^[n]) (f^[n] x) (mfderiv I I (f^[n]) x v.val)‖ := by
    rw [mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hi n _)
      (BlockCharts.mdiff_iterate I hf n _)]
  rw [he,mfderiv_id] at heq
  exact heq

theorem direct_Ks (n : ℕ) :
    A.Ks hf hi n = ⨆ x : M,
      ‖(mfderiv I I (f^[n]) x).comp (S x).subtypeL‖ *
      ‖(mfderiv I I (f.symm^[n]) (f^[n] x)).comp (S (f^[n] x)).subtypeL‖ := by
  simp only [Ks,FiberCocycle.condition,A.forwardNorm,A.backwardNorm]

include A in
theorem direct_equation11_iff :
    Tendsto (fun n : ℕ => Real.log (⨆ x : M,
      ‖(mfderiv I I (f^[n]) x).comp (S x).subtypeL‖ *
      ‖(mfderiv I I (f.symm^[n]) (f^[n] x)).comp (S (f^[n] x)).subtypeL‖) /
        (n : ℝ)) atTop (𝓝 0) ↔ stableSpace.Equation11 hf hi := by
  rw [← A.stableEquation11_iff hf hi]
  simp only [A.direct_Ks hf hi]

end OneSided.AnosovSplitting
