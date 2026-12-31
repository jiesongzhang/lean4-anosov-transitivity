module

public import OneSided.CenteredLog
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A spatial second derivative gives a regular horizontal row

Only derivatives in the vector variable occur. For a fixed exact pair
near a given one, the entire segment from zero to a small input stays
inside the same product neighborhood. The mean value estimate on that
segment gives exponent one, with a constant local to the given pair.
-/

@[expose] public section
open Manifold Filter Topology Metric Set

namespace OneSided.CenteredFamily

noncomputable abbrev spatialNorm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : X → Y) (z : X) : ℝ :=
  ‖fderiv ℝ D z‖

private theorem local_op_bound {A X Y : Type} [TopologicalSpace A] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : A → X →L[ℝ] Y) {s : Set A} {a : A} (hc : ContinuousWithinAt D s a) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[s] a, ‖D t‖ ≤ K := by
  refine ⟨‖D a‖ + 1,?_⟩
  have hc' : Continuous (fun L : X →L[ℝ] Y => ‖L‖) := @continuous_norm (X →L[ℝ] Y) _
  exact (((hc'.tendsto _).comp hc).eventually_lt_const (lt_add_one ‖D a‖)).mono
    (fun _ ht => ht.le)

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}

set_option backward.isDefEq.respectTransparency false in
/-- A locally bounded spatial derivative of the step derivative suffices.
The bound is required only on exact steps. -/
theorem regularRow_of_spatial_bound
    (h : ∀ p q, f (C.π p) = C.π q → ∃ K : ℝ,
      ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0), f (C.π t.1.1) = C.π t.1.2 →
        DifferentiableAt ℝ (C.stepDerivative I log f t.1.1 t.1.2) t.2 ∧
        spatialNorm (C.stepDerivative I log f t.1.1 t.1.2) t.2 ≤ K) :
    C.RegularRow I log f := by
  intro p q he
  obtain ⟨K,hK⟩ := h p q he
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hK
  refine ⟨max K 0,1,le_max_right _ _,zero_lt_one,?_⟩
  filter_upwards [ball_mem_nhds ((p,q),(0 : E × V)) hr] with t ht he'
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at ht
  have hball (w : E × V) (hw : w ∈ ball 0 r) : (t.1,w) ∈ ball ((p,q),0) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ht.1,hw⟩
  let D := C.stepDerivative I log f t.1.1 t.1.2
  have hb : ‖D t.2 - D 0‖ ≤ max K 0 * ‖t.2 - 0‖ :=
    (convex_ball (0 : E × V) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := D) (C := max K 0)
      (fun w hw => (hsub (hball w hw) he').1)
      (fun w hw => (hsub (hball w hw) he').2.trans (le_max_left _ _))
      (mem_ball_self hr) ht.2
  rw [sub_zero] at hb
  rw [Real.rpow_one,← ContinuousLinearMap.comp_sub]
  exact ((ContinuousLinearMap.fst ℝ E V).opNorm_comp_le (D t.2 - D 0)).trans
    ((mul_le_of_le_one_left (norm_nonneg (D t.2 - D 0))
      (ContinuousLinearMap.norm_fst_le ℝ E V)).trans hb)

set_option backward.isDefEq.respectTransparency false in
/-- Joint continuity of the spatial second derivative at exact centers,
relative to exact pairs, supplies the local bound. There is no derivative
with respect to either frame parameter. -/
theorem regularRow_of_spatial_derivative
    (hd : ∀ p q, f (C.π p) = C.π q →
      ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0), f (C.π t.1.1) = C.π t.1.2 →
        DifferentiableAt ℝ (C.stepDerivative I log f t.1.1 t.1.2) t.2)
    (hc : ∀ p q, f (C.π p) = C.π q →
      ContinuousWithinAt (fun t : (T × T) × E × V =>
        fderiv ℝ (C.stepDerivative I log f t.1.1 t.1.2) t.2)
        {t | f (C.π t.1.1) = C.π t.1.2} ((p,q),0)) :
    C.RegularRow I log f := by
  apply C.regularRow_of_spatial_bound
  intro p q he
  obtain ⟨K,hK⟩ := local_op_bound (X := E × V) (Y := E × V →L[ℝ] E × V)
    (fun t : (T × T) × E × V => fderiv ℝ (C.stepDerivative I log f t.1.1 t.1.2) t.2)
    (hc p q he)
  refine ⟨K,?_⟩
  filter_upwards [hd p q he,eventually_nhdsWithin_iff.mp hK] with t ht hbound he'
  exact ⟨ht he',hbound he'⟩

end OneSided.CenteredFamily
