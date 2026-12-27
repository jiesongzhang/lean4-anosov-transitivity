module

public import OneSided.Volume
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Euclidean and leafwise change of variables

These adapters produce the `BranchChange` input used for backward volumes.
Only the coordinate expression needs a derivative. The source and target
leaf parametrizations may be different measurable embeddings into the
ambient space. Their induced measures need agree with the chart densities
only on the portions used in the estimate.

The strict derivative gives open injectivity patches by the inverse
function theorem. Mathlib's Jacobian formula applies separately to each
injective measurable restriction. Overlap on the target is allowed.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal

namespace OneSided.BranchChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s t : Set E} {f : E → E} {T : E → E ≃L[ℝ] E}

/-- Locally invertible strict derivatives suffice to partition into
countably many injectivity regions. The regions here may overlap, since
`BranchChange.bound` later disjointifies them on the source. -/
theorem injectivity_cover (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasStrictFDerivAt f (T x).toContinuousLinearMap x) :
    ∃ U : ℕ → Set E, (⋃ i, U i) = s ∧
      (∀ i, MeasurableSet (U i)) ∧ (∀ i, InjOn f (U i)) := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨fun _ => ∅, by simp, fun _ => MeasurableSet.empty, fun _ => injOn_empty f⟩
  let : Nonempty s := h.to_subtype
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e (x : s) := (hd x x.property).toOpenPartialHomeomorph f
  have hcov : s ⊆ ⋃ x : s, (e x).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, (hd x hx).mem_toOpenPartialHomeomorph_source⟩
  obtain ⟨u,hu⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source) hcov
  refine ⟨fun i => s ∩ (e (u i)).source, ?_, fun i =>
    hs.inter (e (u i)).open_source.measurableSet, fun i => ?_⟩
  · exact (inter_iUnion _ _).symm.trans (inter_eq_self_of_subset_left hu)
  · exact (e (u i)).injOn.mono inter_subset_right

/-- Flat coordinate form. The determinant need only be bounded by the
proposed Jacobian, which may be larger for distorted coordinates. -/
theorem euclidean (μ : Measure E) [IsAddHaarMeasure μ] {J : E → ℝ≥0∞}
    (hs : MeasurableSet s) (ht : t ⊆ f '' s)
    (hd : ∀ x ∈ s, HasStrictFDerivAt f (T x).toContinuousLinearMap x)
    (hJ : ∀ x ∈ s, ENNReal.ofReal |(T x).toContinuousLinearMap.det| ≤ J x) :
    BranchChange μ s t J := by
  obtain ⟨U,he,hm,hi⟩ := injectivity_cover hs hd
  refine ⟨f,U,ht,he,hm,hi,fun u hu hm' _ => ?_⟩
  have hdiff : ∀ x ∈ u, HasFDerivWithinAt f (T x).toContinuousLinearMap u x :=
    fun x hx => (hd x (hu hx)).hasFDerivAt.hasFDerivWithinAt
  exact (addHaar_image_le_lintegral_abs_det_fderiv μ hm' hdiff).trans
    (setLIntegral_mono' hm' (fun x hx => hJ x (hu hx)))

/-- Weighted formula for one injectivity region. The source density is
measurable and finite there. No regularity of the majorant is needed. -/
theorem weighted_injective (μ : Measure E) [IsAddHaarMeasure μ]
    {ρ σ J : E → ℝ≥0∞} {A : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hρ : Measurable ρ) (hfin : ∀ x ∈ s, ρ x < ∞)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x) (hi : InjOn f s)
    (hJ : ∀ x ∈ s, ENNReal.ofReal |(A x).det| * σ (f x) ≤ ρ x * J x) :
    μ.withDensity σ (f '' s) ≤ ∫⁻ x in s, J x ∂μ.withDensity ρ := by
  rw [withDensity_apply σ (measurable_image_of_fderivWithin hs hd hi),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hd hi σ,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable μ hρ J hs
      ((ae_restrict_mem hs).mono hfin)]
  exact setLIntegral_mono' hs hJ

/-- A lower bound for the source density and an upper bound for the
target density suffice to convert an ordinary determinant estimate. -/
theorem density_bound {c C d a b K : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞)
    (ha : c ≤ a) (hb : b ≤ C) (hd : d ≤ K) :
    d * b ≤ a * (K * C / c) := by
  calc
    d * b ≤ K * C := mul_le_mul' hd hb
    _ = c * (K * C / c) := (ENNReal.mul_div_cancel hc hc').symm
    _ ≤ a * (K * C / c) := mul_le_mul' ha le_rfl

variable {X : Type*} [MeasurableSpace X] {p q : E → X} {μ : Measure X}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem restrict_of_local {ν κ : Measure E} {u : Set E}
    (h : ν.restrict s = κ.restrict s) (hu : u ⊆ s) :
    ν.restrict u = κ.restrict u := by
  rw [← Measure.restrict_restrict_of_subset hu, h, Measure.restrict_restrict_of_subset hu]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Integrating a general nonnegative function in an embedded leaf chart.
The ambient topology does not need to induce the topology of the leaf. -/
theorem chart_integral (hp : MeasurableEmbedding p) (J : X → ℝ≥0∞) :
    ∫⁻ y in p '' s, J y ∂μ = ∫⁻ x in s, J (p x) ∂μ.comap p := by
  rw [← Measure.restrict_restrict_of_subset (image_subset_range p s),
    ← hp.map_comap, hp.restrict_map, hp.lintegral_map, preimage_image_eq _ hp.injective]

/-- Change of variables between two different leaf charts, for an
injective restriction of the coordinate map. The ambient measure need
not be finite or even sigma-finite. -/
theorem chart_image_le (vol : Measure E) [IsAddHaarMeasure vol]
    {ρ σ : E → ℝ≥0∞} {J : X → ℝ≥0∞} {A : E → E →L[ℝ] E}
    (hp : MeasurableEmbedding p) (hq : MeasurableEmbedding q)
    (hsrc : (μ.comap p).restrict s = (vol.withDensity ρ).restrict s)
    (hdst : (μ.comap q).restrict (f '' s) = (vol.withDensity σ).restrict (f '' s))
    (hρ : Measurable ρ) (hfin : ∀ x ∈ s, ρ x < ∞)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x)
    (hJ : ∀ x ∈ s, ENNReal.ofReal |(A x).det| * σ (f x) ≤ ρ x * J (p x))
    {u : Set E} (hu : u ⊆ s) (hm : MeasurableSet u) (hi : InjOn f u) :
    μ (q '' (f '' u)) ≤ ∫⁻ y in p '' u, J y ∂μ := by
  have he : μ.comap q (f '' u) = vol.withDensity σ (f '' u) := by
    simpa using congrArg (fun ν : Measure E => ν univ)
      (restrict_of_local hdst (image_mono hu))
  rw [← hq.comap_apply, he, chart_integral hp, restrict_of_local hsrc hu]
  exact weighted_injective vol hm hρ (fun x hx => hfin x (hu hx))
    (fun x hx => (hd x (hu hx)).mono hu) hi (fun x hx => hJ x (hu hx))

/-- Build the area input on the ambient space. The ambient map `F`
has coordinate expression `f` on `s`. No ambient differentiability
or global injectivity is needed. -/
theorem of_charts (vol : Measure E) [IsAddHaarMeasure vol]
    {ρ σ : E → ℝ≥0∞} {J : X → ℝ≥0∞} {F : X → X} {target : Set X}
    (hp : MeasurableEmbedding p) (hq : MeasurableEmbedding q)
    (hsrc : (μ.comap p).restrict s = (vol.withDensity ρ).restrict s)
    (hdst : (μ.comap q).restrict (f '' s) = (vol.withDensity σ).restrict (f '' s))
    (hρ : Measurable ρ) (hfin : ∀ x ∈ s, ρ x < ∞)
    (hs : MeasurableSet s) (ht : target ⊆ F '' (p '' s))
    (hmap : ∀ x ∈ s, F (p x) = q (f x))
    (hd : ∀ x ∈ s, HasStrictFDerivAt f (T x).toContinuousLinearMap x)
    (hJ : ∀ x ∈ s, ENNReal.ofReal |(T x).toContinuousLinearMap.det| * σ (f x) ≤ ρ x * J (p x)) :
    BranchChange μ (p '' s) target J := by
  obtain ⟨U,he,hm,hi⟩ := injectivity_cover hs hd
  have hsub (i) : U i ⊆ s := (subset_iUnion U i).trans he.subset
  refine ⟨F, fun i => p '' U i, ht, by rw [← image_iUnion, he],
    fun i => hp.measurableSet_image.mpr (hm i), ?_, ?_⟩
  · intro i
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    rw [hmap x (hsub i hx), hmap y (hsub i hy)] at hxy
    exact congrArg p (hi i hx hy (hq.injective hxy))
  · intro u hu hmu hiu
    have hpre : p ⁻¹' u ⊆ s :=
      (preimage_mono hu).trans (preimage_image_eq _ hp.injective).subset
    have him : p '' (p ⁻¹' u) = u :=
      image_preimage_eq_of_subset (hu.trans (image_subset_range p s))
    have hc : F '' u = q '' (f '' (p ⁻¹' u)) := by
      calc
        F '' u = F '' (p '' (p ⁻¹' u)) := congrArg (image F) him.symm
        _ = _ := by
          rw [← image_comp, ← image_comp]
          exact EqOn.image_eq (fun x hx => hmap x (hpre hx))
    have hin : InjOn f (p ⁻¹' u) := by
      intro x hx y hy hxy
      apply hp.injective
      apply hiu hx hy
      rw [hmap x (hpre hx), hmap y (hpre hy), hxy]
    have hb := chart_image_le vol hp hq hsrc hdst hρ hfin
      (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hJ hpre
      (hp.measurable hmu) hin
    rwa [← hc, him] at hb

end OneSided.BranchChange
