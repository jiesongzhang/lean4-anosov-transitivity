module

public import OneSided.BundleHolderChange
public import OneSided.ReverseSplitting
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Nearby tangent maps and persistence of expanding rank

The derivative of a C¹ map at a nearby point is compared in coordinates
with both the source and target norms frozen at the center. If one such
map is expanding on a subspace, that subspace cannot meet a transported
contracting space. No continuity assumption on the subspaces is used.
-/

@[expose] public section
open Manifold Bundle Filter Function Topology Module
namespace OneSided.BundleHolder

section
variable {X Y X' Y' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [FiniteDimensional ℝ X']
    {S' U' : Submodule ℝ X'} {U : Submodule ℝ X}

theorem rank_comparison (split : IsCompl U' S')
    (D : X →L[ℝ] Y) (D' : X' →L[ℝ] Y') (P : X →L[ℝ] X') (Q : Y' →L[ℝ] Y)
    (hP : ‖P‖ ≤ 2) (hQ : ‖Q‖ ≤ 2) (hD : ‖D - Q.comp (D'.comp P)‖ ≤ 1)
    (hu : ∀ v ∈ U, ‖v‖ ≤ (1/4 : ℝ)*‖D v‖)
    (hs : ∀ v ∈ S', ‖D' v‖ ≤ (1/4 : ℝ)*‖v‖) :
    finrank ℝ U ≤ finrank ℝ U' := by
  let A := (U'.projectionOnto S' split).comp (P.toLinearMap.comp U.subtype)
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  rw [injective_iff_map_eq_zero]
  intro u he
  have hm : P u.val ∈ S' := (Submodule.projectionOnto_apply_eq_zero_iff split).mp he
  have hp : ‖P u.val‖ ≤ 2*‖u.val‖ := (P.le_opNorm _).trans (by gcongr)
  have hq : ‖Q (D' (P u.val))‖ ≤ 2*‖D' (P u.val)‖ := (Q.le_opNorm _).trans (by gcongr)
  have hd : ‖D u.val - Q (D' (P u.val))‖ ≤ 1*‖u.val‖ :=
    ((D - Q.comp (D'.comp P)).le_opNorm _).trans (by gcongr)
  apply Subtype.ext
  change u.val = 0
  apply norm_le_zero_iff.mp
  linarith [norm_le_norm_sub_add (D u.val) (Q (D' (P u.val))),hu _ u.property,hs _ hm]

end

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem eventually_compare {g : M → M} (hg : ContMDiff I I 1 g) (x : M) :
    ∀ᶠ y in 𝓝 x, ‖carry I x x y‖ ≤ 2 ∧ ‖carry I (g x) (g y) (g x)‖ ≤ 2 ∧
      ‖mfderiv I I g x - (carry I (g x) (g y) (g x)).comp
        ((mfderiv I I g y).comp (carry I x x y))‖ ≤ 1 := by
  let F := inTangentCoordinates I I id g (mfderiv I I g) x
  have hc : ContinuousAt F x := ((hg x).mfderiv_const (m := 0) (by simp)).continuousAt
  let A (y : M) := (write I (g x) (g x)).comp ((F y).comp (read I x x))
  have hA : ContinuousAt A x :=
    continuousAt_const.clm_comp (hc.clm_comp continuousAt_const)
  have he : A x = mfderiv I I g x := by
    ext v
    change write I (g x) (g x) (read I (g x) (g x) (mfderiv I I g x
      (write I x x (read I x x v)))) = _
    rw [write_read (mem_domain I x),write_read (mem_domain I (g x))]
  let B := write I (g x) (g x)
  let D := read I x x
  let δ := (‖B‖ * ‖D‖ + 1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hF : ∀ᶠ y in 𝓝 x, dist (F x) (F y) < δ :=
    (continuousAt_const.dist hc).eventually (gt_mem_nhds (by simpa using hδ))
  have hd : ∀ᶠ y in 𝓝 x, ‖mfderiv I I g x - A y‖ ≤ 1 := by
    filter_upwards [hF] with y hy
    rw [dist_eq_norm] at hy
    have he' : mfderiv I I g x - A y = B.comp ((F x - F y).comp D) := by
      rw [← he]
      ext v
      simp only [A,B,D,ContinuousLinearMap.comp_apply,sub_apply,map_sub]
    rw [he']
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    calc
      _ ≤ ‖B‖ * (δ * ‖D‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
      _ = (‖B‖ * ‖D‖) * δ := by ring
      _ ≤ 1 := by
        unfold δ
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
  filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt W (TangentSpace I) x
    one_lt_two, (hg.continuous.tendsto x).eventually
      (eventually_norm_symmL_trivializationAt_self_comp_lt W (TangentSpace I) (g x)
        one_lt_two),hd] with y hp hq hy
  exact ⟨hp.le,hq.le,hy⟩

end OneSided.BundleHolder

