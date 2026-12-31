module

public import OneSided.NormalizedDisk
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Constructing leaf volume from centered coordinate frames

For each parametrization take Haar measure weighted by the absolute
Jacobian of the transition to the frame at the current point. On any
overlap the Jacobians transform by the chain rule, so the local measures
agree. They glue by taking a countable disjoint refinement. No measure
on the leaf is postulated.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S : Type} [MetricSpace S] [MeasurableSpace S]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Centered, nearly isometric charts, with a Borel choice of frame.
Outside their domains we take Borel extensions, for example by a
constant value. -/
structure LeafFrames (c : S → OpenPartialHomeomorph E S) (ρ : ℝ) where
  radius : 0 < ρ
  center : ∀ x, c x 0 = x
  source : ∀ x, ball 0 (4 * ρ) ⊆ (c x).source
  target : ∀ x, ball x (4 * ρ) ⊆ (c x).target
  param : ∀ x, LipschitzOnWith (33/32) (c x) (c x).source
  coord : ∀ x, LipschitzOnWith (33/32) (c x).symm (c x).target
  A : S → E → E ≃L[ℝ] E
  transition : ∀ x z, z ∈ (c x).source →
    HasStrictFDerivAt ((c (c x z)).symm ∘ c x) (A x z).toContinuousLinearMap z
  param_borel : Measurable (fun p : S × E => c p.1 p.2)
  coord_borel : Measurable (fun p : S × S => (c p.1).symm p.2)

namespace LeafFrames

variable {c : S → OpenPartialHomeomorph E S} {ρ : ℝ} (H : LeafFrames c ρ)

noncomputable def weight (x : S) : E → ℝ≥0∞ :=
  Function.extend (Subtype.val : (c x).source → E)
    (fun z => ENNReal.ofReal |(H.A x z.val).toContinuousLinearMap.det|) (fun _ => 0)

theorem weight_eq (x z) (hz : z ∈ (c x).source) :
    H.weight x z = ENNReal.ofReal |(H.A x z).toContinuousLinearMap.det| :=
  Subtype.val_injective.extend_apply _ _ (⟨z,hz⟩ : (c x).source)

include H in
theorem eval (x : S) : Measurable (c x) :=
  H.param_borel.comp (measurable_const.prodMk measurable_id)

include H in
theorem center_target (x : S) : x ∈ (c x).target :=
  H.target x (mem_ball_self (by linarith [H.radius]))

/-- The derivative of a transition between any two fixed charts. -/
theorem change_deriv {x y : S} {z : E} (hx : z ∈ (c x).source)
    (hy : c x z ∈ (c y).target) :
    HasFDerivAt ((c y).symm ∘ c x) ((H.A y ((c y).symm (c x z))).symm.toContinuousLinearMap.comp
      (H.A x z).toContinuousLinearMap) z := by
  let u := c x z
  let t := (c y).symm u
  have ht : t ∈ (c y).source := (c y).map_target hy
  have he : c y t = u := (c y).right_inv hy
  have h₀ : (c u).symm u = 0 := by
    have hf := (c u).left_inv (H.source u (mem_ball_self (by linarith [H.radius])))
    rwa [H.center u] at hf
  have hc : ContinuousAt ((c y).symm ∘ c u) 0 := by
    apply ContinuousAt.comp _ ((c u).continuousAt (H.source u (mem_ball_self
      (by linarith [H.radius]))))
    exact (c y).symm.continuousAt (by rw [H.center u]; exact hy)
  have hd : HasFDerivAt ((c u).symm ∘ c y) (H.A y t).toContinuousLinearMap
      (((c y).symm ∘ c u) 0) := by
    rw [comp_apply,H.center u]
    have h := (H.transition y t ht).hasFDerivAt
    rw [he] at h
    exact h
  have hg : HasFDerivAt ((c y).symm ∘ c u) (H.A y t).symm.toContinuousLinearMap
      (((c u).symm ∘ c x) z) := by
    rw [show ((c u).symm ∘ c x) z = 0 from h₀]
    apply HasFDerivAt.of_local_left_inverse hc hd
    have hp := H.source u (mem_ball_self (by linarith [H.radius]))
    have hu := ((c u).continuousAt hp).tendsto
    rw [H.center u] at hu
    filter_upwards [hu.eventually ((c y).eventually_right_inverse hy),
      (c u).eventually_left_inverse hp] with v hv hw
    simp only [comp_apply,hv,hw]
  apply (hg.comp z (H.transition x z hx).hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [((c x).continuousAt hx).tendsto.eventually
    ((c u).eventually_right_inverse (H.center_target u))] with v hv
  simp only [comp_apply,hv]

variable [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable_weight (x : S) : Measurable (H.weight x) := by
  let f (p : (c x).source) (v : E) := (c (c x p.val)).symm (c x (v + p.val))
  have hf (v) : Measurable (fun a => f a v) :=
    H.coord_borel.comp (((H.eval x).comp measurable_subtype_coe).prodMk
      ((H.eval x).comp (measurable_const.add measurable_subtype_coe)))
  have hd (p : (c x).source) : HasFDerivAt (f p) (H.A x p.val).toContinuousLinearMap 0 := by
    have h : HasFDerivAt ((c (c x p.val)).symm ∘ c x) (H.A x p.val).toContinuousLinearMap
        ((fun v => v + p.val) 0) := by
      simp only [zero_add]
      exact (H.transition _ _ p.property).hasFDerivAt
    exact h.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const p.val)
  have hm := measurable_derivative_family hf hd
  exact (MeasurableEmbedding.subtype_coe (c x).open_source.measurableSet).measurable_extend
    (ContinuousLinearMap.continuous_det.abs.measurable.comp hm).ennreal_ofReal measurable_const

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem det_cancel (A B : E ≃L[ℝ] E) :
    ENNReal.ofReal |(B.symm.toContinuousLinearMap.comp A.toContinuousLinearMap).det| *
      ENNReal.ofReal |B.toContinuousLinearMap.det| =
      ENNReal.ofReal |A.toContinuousLinearMap.det| := by
  let T := B.symm.toContinuousLinearMap.comp A.toContinuousLinearMap
  have he : B.toContinuousLinearMap.toLinearMap.comp T.toLinearMap = A.toContinuousLinearMap.toLinearMap :=
    by ext v; exact B.apply_symm_apply _
  rw [mul_comm, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← LinearMap.det_comp, he]

variable (vol : Measure E) [vol.IsAddHaarMeasure]

theorem integral_change {x y : S} {U : Set E} (hm : MeasurableSet U)
    (hx : U ⊆ (c x).source) (hy : MapsTo (c x) U (c y).target) :
    (∫⁻ z in ((c y).symm ∘ c x) '' U, H.weight y z ∂vol) =
      ∫⁻ z in U, H.weight x z ∂vol := by
  let f := (c y).symm ∘ c x
  let F (z : E) := (H.A y (f z)).symm.toContinuousLinearMap.comp (H.A x z).toContinuousLinearMap
  have hd : ∀ z ∈ U, HasFDerivWithinAt f (F z) U z :=
    fun _ hz => (H.change_deriv (hx hz) (hy hz)).hasFDerivWithinAt
  have hi : InjOn f U := (c y).symm.injOn.comp ((c x).injOn.mono hx) hy
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul vol hm hd hi]
  apply setLIntegral_congr_fun hm
  intro z hz
  dsimp only
  rw [H.weight_eq _ _ (hx hz), H.weight_eq _ _ (show f z ∈ _ from (c y).map_target (hy hz))]
  exact det_cancel _ _

/-- Extend the volume of one chart by zero outside it. -/
noncomputable def localVolume (x : S) : Measure S :=
  ((vol.withDensity (H.weight x)).restrict (c x).source).map (c x)

omit [FiniteDimensional ℝ E] [vol.IsAddHaarMeasure] in
theorem local_apply (x : S) {U : Set S} (hu : MeasurableSet U) :
    H.localVolume vol x U =
      ∫⁻ z in ((c x) ⁻¹' U ∩ (c x).source), H.weight x z ∂vol := by
  rw [localVolume, Measure.map_apply (H.eval x) hu, Measure.restrict_apply ((H.eval x) hu),
    withDensity_apply _ (((H.eval x) hu).inter (c x).open_source.measurableSet)]

/-- On an overlap, the pointwise transition determinants cancel exactly. -/
theorem overlap (x y : S) {U : Set S} (hu : MeasurableSet U) (hx : U ⊆ (c x).target)
    (hy : U ⊆ (c y).target) : H.localVolume vol x U = H.localVolume vol y U := by
  let V := (c x) ⁻¹' U ∩ (c x).source
  have hm : MeasurableSet V := ((H.eval x) hu).inter (c x).open_source.measurableSet
  have ht : MapsTo (c x) V (c y).target := fun _ hz => hy hz.1
  have he : ((c y).symm ∘ c x) '' V = (c y) ⁻¹' U ∩ (c y).source := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨?_,(c y).map_target (ht hv)⟩
      rw [mem_preimage,comp_apply,(c y).right_inv (ht hv)]
      exact hv.1
    · rintro ⟨hz,hs⟩
      have hh := hx hz
      refine ⟨(c x).symm (c y z), ⟨?_,(c x).map_target hh⟩, ?_⟩
      · rw [mem_preimage,(c x).right_inv hh]
        exact hz
      · rw [comp_apply,(c x).right_inv hh,(c y).left_inv hs]
  rw [H.local_apply _ _ hu,H.local_apply _ _ hu,← he]
  exact (H.integral_change vol hm inter_subset_right ht).symm

variable [BorelSpace S] [ProperSpace S]

/-- Glue the local measures along a countable disjoint refinement of
the cover by the chart images. Equality on overlaps proves the desired
formula for every chart, including those outside the refinement. -/
theorem exists_volume :
    ∃ μ : Measure S, ∀ x : S, ∀ U ⊆ (c x).target, MeasurableSet U →
      μ U = H.localVolume vol x U := by
  rcases isEmpty_or_nonempty S with h|h
  · exact ⟨0,fun x => isEmptyElim x⟩
  obtain ⟨a,ha⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set S)).indexed_countable_subcover
    (fun x => (c x).target) (fun x => (c x).open_target)
    (fun x _ => mem_iUnion.mpr ⟨x,H.center_target x⟩)
  let V (n : ℕ) := (c (a n)).target
  let W := disjointed V
  have hm (n) : MeasurableSet (W n) :=
    MeasurableSet.disjointed (f := V) (fun i => (c (a i)).open_target.measurableSet) n
  have hc : (⋃ n, W n) = univ := iUnion_disjointed.trans (subset_univ _ |>.antisymm ha)
  refine ⟨Measure.sum fun n => (H.localVolume vol (a n)).restrict (W n), ?_⟩
  intro x U hx hu
  have he : (⋃ n, U ∩ W n) = U := by rw [← inter_iUnion, hc,inter_univ]
  have hd : Pairwise (Disjoint on fun n => U ∩ W n) :=
    fun _ _ h => (disjoint_disjointed V h).mono inter_subset_right inter_subset_right
  rw [Measure.sum_apply _ hu]
  conv_rhs => rw [← he,measure_iUnion hd (fun n => hu.inter (hm n))]
  apply tsum_congr
  intro n
  rw [Measure.restrict_apply hu]
  exact H.overlap vol (a n) x (hu.inter (hm n))
    (inter_subset_right.trans (disjointed_subset V n)) (inter_subset_left.trans hx)

/-- Leaf volume associated to the chosen Haar normalization. -/
noncomputable def volume : Measure S := (H.exists_volume vol).choose

theorem volume_apply (x : S) {t : Set E} (ht : t ⊆ (c x).source) (hm : MeasurableSet t) :
    H.volume vol (c x '' t) = ∫⁻ z in t, H.weight x z ∂vol := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hi := hm.image_of_continuousOn_injOn ((c x).continuousOn.mono ht) ((c x).injOn.mono ht)
  have hp : c x '' t ⊆ (c x).target := by
    rintro _ ⟨z,hz,rfl⟩
    exact (c x).map_source (ht hz)
  have he : (c x) ⁻¹' (c x '' t) ∩ (c x).source = t := by
    ext z
    constructor
    · rintro ⟨⟨u,hu,heq⟩,hz⟩
      exact (c x).injOn (ht hu) hz heq ▸ hu
    · exact fun hz => ⟨mem_image_of_mem _ hz,ht hz⟩
  rw [volume,(H.exists_volume vol).choose_spec x _ hp hi, H.local_apply vol x hi,he]

/-- The volume and all the quantitative chart data now come from the
same frame system. -/
noncomputable def normalized : NormalizedCharts c vol (H.volume vol) ρ where
  radius := H.radius
  center := H.center
  source := H.source
  target := H.target
  param := H.param
  coord := H.coord
  A := H.A
  transition := H.transition
  w := H.weight
  measurable := H.measurable_weight
  density := H.weight_eq
  volume := fun x _ ht hm => H.volume_apply vol x ht hm

end LeafFrames
end OneSided
