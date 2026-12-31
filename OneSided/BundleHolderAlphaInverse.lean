module

public import OneSided.BundleHolderAlphaComposition
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hölder regularity of the inverse derivative

In finite dimension it suffices to have a differentiable local right
inverse. The identity on derivatives forces invertibility. Its formula
first gives C¹ regularity and then the two-point Hölder estimate.
-/

@[expose] public section
open Manifold Function Filter Topology
namespace OneSided
open BundleHolder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem inverse_from_right {L R : E →L[ℝ] E}
    (h : L.comp R = ContinuousLinearMap.id ℝ E) :
    L.IsInvertible ∧ L.inverse = R := by
  have he (x : E) : L (R x) = x := congrArg (fun T : E →L[ℝ] E => T x) h
  have hi : Injective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr
    (fun y => ⟨R y,he y⟩)
  have h' : R.comp L = ContinuousLinearMap.id ℝ E := by
    ext x
    exact hi (he (L x))
  exact ⟨.of_inverse h h',ContinuousLinearMap.inverse_eq h h'⟩

theorem COneHolderAt.of_right_inverse {F G : E → E} {z : E}
    (hf : COneHolderAt F (G z)) (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ G y)
    (h : F ∘ G =ᶠ[𝓝 z] id) : COneHolderAt G z := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hc := hg.self_of_nhds.continuousAt
  let D := fderiv ℝ F ∘ G
  have he : ∀ᶠ y in 𝓝 z, (D y).IsInvertible ∧ (D y).inverse = fderiv ℝ G y := by
    filter_upwards [hc.eventually (hf.c1.eventually (by norm_num)),hg,h.eventually_nhds]
      with y hy hz he
    apply inverse_from_right
    have hd := fderiv_comp y (hy.differentiableAt one_ne_zero) hz
    rw [EventuallyEq.fderiv_eq he,fderiv_id] at hd
    exact hd.symm
  have hinv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (D z) :=
    he.self_of_nhds.1.contDiffAt_map_inverse
  have hh : ContinuousAt D z := hf.deriv.continuousAt.comp hc
  have hcont : ∀ᶠ y in 𝓝 z, ContinuousAt (fderiv ℝ G) y := by
    filter_upwards [he.eventually_nhds,hh.eventually (hinv.eventually (by norm_num)),
      hc.eventually hf.deriv.eventually,hg] with y h₁ h₂ h₃ h₄
    exact (h₂.continuousAt.comp (h₃.continuousAt.comp h₄.continuousAt)).congr_of_eventuallyEq
      (h₁.mono fun _ hy => hy.2.symm)
  have h₁ : ContDiffAt ℝ 1 G z := by
    refine contDiffAt_one_iff.mpr ⟨fderiv ℝ G,_,hcont.and hg,?_,?_⟩
    · exact fun _ hy => hy.1.continuousWithinAt
    · exact fun _ hy => hy.2.hasFDerivAt
  exact ⟨h₁,((hf.deriv.comp_c1 h₁).smooth _ hinv).congr (he.mono fun _ hy => hy.2)⟩

end OneSided
