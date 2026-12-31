module

public import OneSided.FrameJoint
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Joint regularity from the parametrizations

Use the extended charts of the source and target at one exact step.
Differentiating the equation of the step gives an identity between
three linear maps in fixed normed spaces. The target derivative can
be cancelled near the base point using a left inverse there. This
requires no regularity in the parameters of the inverse charts and
works for manifolds with corners.
-/

@[expose] public section

open Manifold Function Bundle Filter Topology Metric Set
open scoped ContDiff

namespace OneSided.FrameAtlas

section Cancel

variable {X Y Z : Type} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Cancellation of a continuous family of linear maps, given just
one continuous left inverse at the point in question. -/
private theorem cancel {x : X} {A : X → Y →L[ℝ] Z} {D : X → Y →L[ℝ] Y}
    (ha : ContinuousAt A x) (hd : ContinuousAt (fun y => (A y).comp (D y)) x)
    {S : Z →L[ℝ] Y} (hs : LeftInverse S (A x)) :
    ContinuousAt D x := by
  let K := ‖S‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hbound (T : Y →L[ℝ] Y) : ‖T‖ ≤ K * ‖(A x).comp T‖ := by
    have he : S.comp ((A x).comp T) = T := by
      ext v
      exact hs (T v)
    exact (congrArg norm he.symm).trans_le
      ((S.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)))
  have ht : Tendsto (fun y => ‖(A y).comp (D y) - (A y).comp (D x)‖) (𝓝 x)
      (𝓝 ‖(A x).comp (D x) - (A x).comp (D x)‖) :=
    (hd.sub (ha.clm_comp (continuousAt_const (y := D x)))).norm.tendsto
  simp only [sub_self,norm_zero] at ht
  have hu := ht.const_mul (2*K)
  rw [mul_zero] at hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  have ht' : Tendsto (fun y => K * ‖A x - A y‖) (𝓝 x) (𝓝 0) := by
    have hm : Tendsto (fun y => K * ‖A x - A y‖) (𝓝 x) (𝓝 (K * ‖A x - A x‖)) :=
      ((continuousAt_const (y := A x)).sub ha).norm.tendsto.const_mul K
    rwa [sub_self,norm_zero,mul_zero] at hm
  filter_upwards [ht'.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with y hy
  let T := D y - D x
  have he : ‖(A x).comp T‖ ≤ ‖A x - A y‖ * ‖T‖ + ‖(A y).comp T‖ := by
    have hh := norm_sub_le ((A x - A y).comp T) (-(A y).comp T)
    rw [sub_neg_eq_add,← ContinuousLinearMap.add_comp,sub_add_cancel,norm_neg] at hh
    exact hh.trans (add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _)
  have hb := (hbound T).trans (mul_le_mul_of_nonneg_left he hK.le)
  change dist (D y) (D x) ≤ 2*K * ‖(A y).comp (D y) - (A y).comp (D x)‖
  rw [dist_eq_norm,← ContinuousLinearMap.comp_sub]
  change ‖T‖ ≤ 2*K * ‖(A y).comp T‖
  linarith only [hb,mul_le_mul_of_nonneg_right hy.le (norm_nonneg T)]

end Cancel

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {F : FrameAtlas M T E V}

/-- Joint continuity of the spatial derivative of the parametrizations
at their centers. The reference chart is fixed during each limit. -/
def JointParam (F : FrameAtlas M T E V) (I : ModelWithCorners ℝ W H) : Prop :=
  ∀ p : T, ContinuousAt (fun y : T × E × V =>
    fderiv ℝ (extChartAt I (F.π p) ∘ F.φ y.1) y.2) (p,0)

variable [IsManifold I 1 M]

section Coordinates

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → M} {z : X} {a : M}

set_option backward.isDefEq.respectTransparency false in
private theorem chart_deriv (hP : MDifferentiableAt 𝓘(ℝ,X) I P z)
    (ha : P z ∈ (chartAt H a).source) (v : X) :
    fderiv ℝ (extChartAt I a ∘ P) z v =
      (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ (P z)
        (mfderiv 𝓘(ℝ,X) I P z v) := by
  have he := mfderiv_comp_apply z (mdifferentiableAt_extChartAt ha) hP v
  rw [mfderiv_eq_fderiv] at he
  rw [TangentBundle.continuousLinearMapAt_trivializationAt ha]
  exact he

set_option backward.isDefEq.respectTransparency false in
private theorem chart_left (hP : IsLocalDiffeomorphAt 𝓘(ℝ,X) I 1 P z)
    (ha : P z ∈ (chartAt H a).source) :
    ∃ S : W →L[ℝ] X, LeftInverse S (fderiv ℝ (extChartAt I a ∘ P) z) := by
  let e := hP.mfderivToContinuousLinearEquiv one_ne_zero
  let C := trivializationAt W (TangentSpace I) a
  have hC : P z ∈ C.baseSet := ha
  refine ⟨e.symm.toContinuousLinearMap.comp (C.symmL ℝ (P z)),?_⟩
  intro v
  rw [chart_deriv (hP.mdifferentiableAt one_ne_zero) ha]
  change e.symm (C.symmL ℝ (P z) (C.continuousLinearMapAt ℝ (P z) (e v))) = v
  rw [C.symmL_continuousLinearMapAt hC,e.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem chart_comp (hf : MDifferentiable I I f)
    (hP : MDifferentiableAt 𝓘(ℝ,X) I P z)
    (ha : P z ∈ (chartAt H a).source) (hb : f (P z) ∈ (chartAt H (f a)).source) :
    fderiv ℝ (extChartAt I (f a) ∘ (f ∘ P)) z =
      (inTangentCoordinates I I id f (mfderiv I I f) a (P z)).comp
        (fderiv ℝ (extChartAt I a ∘ P) z) := by
  let C := trivializationAt W (TangentSpace I) a
  have hC : P z ∈ C.baseSet := ha
  ext v
  rw [chart_deriv ((hf _).comp z hP) hb,ContinuousLinearMap.comp_apply,
    chart_deriv hP ha,mfderiv_comp_apply z (hf _) hP]
  let Q := (trivializationAt W (TangentSpace I) (f a)).continuousLinearMapAt ℝ (f (P z))
  let u := mfderiv 𝓘(ℝ,X) I P z v
  change Q (mfderiv I I f (P z) u) =
    Q (mfderiv I I f (P z) (C.symmL ℝ (P z) (C.continuousLinearMapAt ℝ (P z) u)))
  rw [C.symmL_continuousLinearMapAt hC]

end Coordinates

namespace Smooth

variable (h : F.Smooth I) {p q : T}
include h

/-- The equation of a lifted step differentiated in two fixed charts. -/
private theorem step_identity (hf : ContMDiff I I 1 f)
    (he : f (F.π p) = F.π q) :
    ∀ᶠ w : (T × T) × E × V in 𝓝 ((p,q),0),
      (fderiv ℝ (extChartAt I (F.π q) ∘ F.φ w.1.2) (F.step f w.1.1 w.1.2 w.2)).comp
        (F.D f w.1.1 w.1.2 w.2) =
      (inTangentCoordinates I I id f (mfderiv I I f) (F.π p) (F.φ w.1.1 w.2)).comp
        (fderiv ℝ (extChartAt I (F.π p) ∘ F.φ w.1.1) w.2) := by
  have hs : Tendsto (fun w : (T × T) × E × V => (w.1.1,w.2))
      (𝓝 ((p,q),0)) (𝓝 (p,0)) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have ht : Tendsto (fun w : (T × T) × E × V => F.φ w.1.1 w.2)
      (𝓝 ((p,q),0)) (𝓝 (F.π p)) :=
    (F.at_zero p).comp hs
  filter_upwards [F.near he,h.steps hf (p,q) he,ht.eventually (chart_source_mem_nhds H _),
    ((f.continuous.tendsto _).comp ht).eventually (chart_source_mem_nhds H _),
    continuousAt_snd.eventually (ball_mem_nhds _ F.radius),
    (F.step_tendsto he).eventually (ball_mem_nhds _ F.radius)] with w hw hd hx hy hz hb
  obtain ⟨⟨u,v⟩,z⟩ := w
  have ha : ContMDiffAt 𝓘(ℝ,E × V) I 1 (F.φ u) z :=
    (h u z (by simpa only [mem_ball,dist_zero_right] using hz)).contMDiffAt
  have hc : ContMDiffAt 𝓘(ℝ,E × V) I 1 (F.φ v) (F.step f u v z) :=
    (h v _ (by simpa only [mem_ball,dist_zero_right] using hb)).contMDiffAt
  have heq : F.φ v (F.step f u v z) = f (F.φ u z) := F.right _ _ hw
  have hb' : F.φ v (F.step f u v z) ∈ (chartAt H (F.π q)).source := by
    rw [heq,← he]
    exact hy
  have hder := mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_extChartAt (I := I) hb').comp _ (hc.mdifferentiableAt one_ne_zero))
  have hu : ContinuousAt (fun t => dist (F.π v) (f (F.φ u t))) z :=
    continuousAt_const.dist (f.continuous.continuousAt.comp ha.continuousAt)
  have hr : (extChartAt I (F.π q) ∘ F.φ v) ∘ F.step f u v =ᶠ[𝓝 z]
      extChartAt I (F.π q) ∘ (f ∘ F.φ u) := by
    filter_upwards [hu.eventually (gt_mem_nhds hw)] with y hy'
    exact congrArg (extChartAt I (F.π q)) (F.right v _ hy')
  have hh := chart_comp (hf.mdifferentiable one_ne_zero)
    (ha.mdifferentiableAt one_ne_zero) (a := F.π p) hx hy
  rw [he] at hh
  exact (fderiv_comp z hder hd).symm.trans (hr.fderiv_eq.trans hh)

/-- Continuity of the spatial derivatives in the forward chart family
alone implies joint continuity of the one-step derivatives. -/
theorem joint (hf : ContMDiff I I 1 f) (hp : F.JointParam I) : F.Joint f := by
  intro p q he
  let A (w : (T × T) × E × V) := fderiv ℝ (extChartAt I (F.π q) ∘ F.φ w.1.2)
    (F.step f w.1.1 w.1.2 w.2)
  have hA : ContinuousAt A ((p,q),0) := by
    have ht : Tendsto (fun w : (T × T) × E × V => (w.1.2,F.step f w.1.1 w.1.2 w.2))
        (𝓝 ((p,q),0)) (𝓝 (q,0)) :=
      (continuous_fst.snd.tendsto _).prodMk_nhds (F.step_tendsto he)
    unfold ContinuousAt A
    simp only [F.zero he]
    exact (hp q).tendsto.comp ht
  have hi : ∃ S : W →L[ℝ] E × V, LeftInverse S (A ((p,q),0)) := by
    simp only [A,F.zero he]
    exact chart_left (h.center q) (by rw [F.center]; simp)
  obtain ⟨S,hS⟩ := hi
  have hs : Tendsto (fun w : (T × T) × E × V => (w.1.1,w.2))
      (𝓝 ((p,q),0)) (𝓝 (p,0)) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hP : ContinuousAt (fun w : (T × T) × E × V =>
      fderiv ℝ (extChartAt I (F.π p) ∘ F.φ w.1.1) w.2) ((p,q),0) :=
    (hp p).tendsto.comp hs
  have hc : ContinuousAt (inTangentCoordinates I I id f (mfderiv I I f) (F.π p)) (F.π p) :=
    ((hf _).mfderiv_const (m := 0) (by simp)).continuousAt
  have hD : ContinuousAt (fun w : (T × T) × E × V =>
      inTangentCoordinates I I id f (mfderiv I I f) (F.π p) (F.φ w.1.1 w.2)) ((p,q),0) := by
    unfold ContinuousAt
    simp only [F.center]
    exact hc.tendsto.comp ((F.at_zero p).comp hs)
  exact cancel hA ((hD.clm_comp hP).congr_of_eventuallyEq (h.step_identity hf he)) hS

/-- The same assumption suffices simultaneously for all iterates, including zero. -/
theorem joint_iterate (hf : ContMDiff I I 1 f) (hp : F.JointParam I) (N : ℕ) :
    F.Joint (power f N) :=
  h.joint (f := power f N) (hf.iterate N) hp

end Smooth
end OneSided.FrameAtlas
