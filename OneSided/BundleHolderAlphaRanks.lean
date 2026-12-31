module

public import OneSided.BundleHolderAlphaComparison
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Constant ranks already for C¹ dynamics

Each expanding rank is lower semicontinuous by a finite-time separation
estimate. Applying the same argument to the inverse accounts for the
other rank. Their sum is the dimension of the model space.
-/

@[expose] public section
open Manifold Bundle Filter Function Topology Module
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (hf : ContMDiff I I 1 f)

include A hf

theorem expanding_rank_lower (x : M) :
    ∀ᶠ y in 𝓝 x, finrank ℝ (U x) ≤ finrank ℝ (U y) := by
  obtain ⟨C,q,_,hq,hq',h⟩ := A.bounds
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)).exists
  filter_upwards [BundleHolder.eventually_compare (hf.iterate n) x] with y hy
  refine BundleHolder.rank_comparison (A.split y).symm _ _ _ _
    hy.1 hy.2.1 hy.2.2 (fun v hv => ?_) (fun v hv => ?_)
  · exact ((h n x).2 v hv).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  · exact ((h n y).1 v hv).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))

variable (hi : ContMDiff I I 1 f.symm)

include hi

theorem locally_constant_ranks (x : M) :
    ∀ᶠ y in 𝓝 x, finrank ℝ (S x) = finrank ℝ (S y) ∧
      finrank ℝ (U x) = finrank ℝ (U y) := by
  have B := A.reverse (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)
  have hr (z : M) : finrank ℝ (S z) + finrank ℝ (U z) = finrank ℝ W :=
    (Submodule.finrank_add_eq_of_isCompl (A.split z)).trans
      (tangentSpaceCastModel I z).toLinearEquiv.finrank_eq
  filter_upwards [A.expanding_rank_lower hf x,B.expanding_rank_lower hi x] with y hu hs
  have hx := hr x
  have hy := hr y
  omega

theorem constant_ranks_c1 [PreconnectedSpace M] (x y : M) :
    finrank ℝ (S x) = finrank ℝ (S y) ∧ finrank ℝ (U x) = finrank ℝ (U y) := by
  let R (z : M) := (finrank ℝ (S z),finrank ℝ (U z))
  have hR : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [A.locally_constant_ranks hf hi z] with w hw
    exact Prod.ext hw.1.symm hw.2.symm
  have he := hR.apply_eq_of_preconnectedSpace x y
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end OneSided.AnosovSplitting
