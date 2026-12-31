module

public import OneSided.CutoffEnergy
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Intrinsic change of variables on a disk

A fixed parametrization of the leaf has density given by the determinant
of the transition to a centered orthonormal chart. In two such fixed
parametrizations the usual Haar change of variables applies. The source
and target transition determinants cancel, leaving precisely the
determinant of the derivative in the moving centered charts.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y]
  [MeasurableSpace S] [MeasurableSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {vol : Measure E} {σ : Measure S} {ν : Measure Y}

/-- A fixed chart with volume normalized by the given pointwise frames.
Only the part in D needs to be compatible with these frames. -/
structure DensityChart (c : S → OpenPartialHomeomorph E S) (D : Set S)
    (vol : Measure E) (σ : Measure S) where
  param : OpenPartialHomeomorph E S
  A : E → E ≃L[ℝ] E
  ρ : E → ℝ≥0∞
  measurable : Measurable ρ
  transition : ∀ z ∈ param.source, param z ∈ D →
    HasFDerivAt ((c (param z)).symm ∘ param) (A z).toContinuousLinearMap z
  density : ∀ z ∈ param.source, param z ∈ D →
    ρ z = ENNReal.ofReal |(A z).toContinuousLinearMap.det|
  volume : ∀ t ⊆ param.source, MapsTo param t D → MeasurableSet t →
    σ (param '' t) = ∫⁻ z in t, ρ z ∂vol

variable [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace S] [BorelSpace Y]

/-- Integrate an arbitrary nonnegative weight, even if the weight is
not known to be measurable. -/
theorem DensityChart.integral {c : S → OpenPartialHomeomorph E S} {D : Set S}
    (C : DensityChart c D vol σ) {s : Set E}
    (hm : MeasurableSet s) (hs : s ⊆ C.param.source) (hD : MapsTo C.param s D)
    (w : S → ℝ≥0∞) :
    (∫⁻ y in C.param '' s, w y ∂σ) = ∫⁻ z in s, C.ρ z * w (C.param z) ∂vol := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have he := ContinuousOn.measurableEmbedding hm (C.param.continuousOn.mono hs)
    (C.param.injOn.mono hs)
  have hv := MeasurableEmbedding.subtype_coe hm
  have heq : σ.comap (s.domRestrict C.param) =
      (vol.withDensity C.ρ).comap (Subtype.val : s → E) := by
    ext u hu
    have hu' := hv.measurableSet_image.mpr hu
    have hsub : Subtype.val '' u ⊆ s := by rintro _ ⟨z,_,rfl⟩; exact z.property
    rw [he.comap_apply, hv.comap_apply, withDensity_apply C.ρ hu',
      ← C.volume _ (hsub.trans hs) (hD.mono_left hsub) hu', image_image]
    rfl
  have hfin : ∀ᵐ z ∂vol.restrict s, C.ρ z < ⊤ := by
    filter_upwards [ae_restrict_mem hm] with z hz
    rw [C.density z (hs hz) (hD hz)]
    exact ENNReal.ofReal_lt_top
  have hh := setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    vol C.measurable (fun z => w (C.param z)) hm hfin
  rw [← Set.range_domRestrict, ← he.map_comap, he.lintegral_map, heq]
  change (∫⁻ a : s, w (C.param a.val) ∂(vol.withDensity C.ρ).comap Subtype.val) = _
  rw [← hv.lintegral_map (fun z => w (C.param z)), hv.map_comap, Subtype.range_coe]
  exact hh

namespace SmoothDisk

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem jac_comp (A B : E →L[ℝ] E) :
    ENNReal.ofReal |(A.comp B).det| = ENNReal.ofReal |A.det| * ENNReal.ofReal |B.det| := by
  have he : (A.comp B).det = A.det * B.det := LinearMap.det_comp A.toLinearMap B.toLinearMap
  rw [he, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem cancel_transition (A B T : E ≃L[ℝ] E) :
    let F := B.symm.toContinuousLinearMap.comp
      (T.toContinuousLinearMap.comp A.toContinuousLinearMap)
    ENNReal.ofReal |F.det| * ENNReal.ofReal |B.toContinuousLinearMap.det| =
      ENNReal.ofReal |A.toContinuousLinearMap.det| * ENNReal.ofReal |T.toContinuousLinearMap.det| := by
  intro F
  have he : B.toContinuousLinearMap.comp F =
      T.toContinuousLinearMap.comp A.toContinuousLinearMap := by
    ext v
    exact B.apply_symm_apply _
  rw [mul_comm, ← jac_comp, he, jac_comp, mul_comm]

variable {d : ℕ} {x : S} {r : ℝ} {f : S → Y} (P : SmoothDisk d E x r f)
  (C : DensityChart P.src (closedBall x r) vol σ)
  (B : DensityChart (fun y => (P.dst y).symm) (f '' closedBall x r) vol ν)

omit [MeasurableSpace S] [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace S] [BorelSpace Y] in
private theorem target_transition {y : Y} (h : y ∈ B.param.target)
    (hy : y ∈ f '' closedBall x r) :
    HasFDerivAt (B.param.symm ∘ (P.dst y).symm)
      (B.A (B.param.symm y)).symm.toContinuousLinearMap 0 := by
  let q := P.dst y
  have hq : y ∈ q.source := (P.target y).1
  have h₀ : q y = 0 := (P.target y).2
  have h₁ : (0 : E) ∈ q.target := h₀ ▸ q.map_source hq
  have h₂ : q.symm 0 = y := h₀ ▸ q.left_inv hq
  have hc : ContinuousAt (B.param.symm ∘ q.symm) 0 := by
    apply ContinuousAt.comp
    · exact B.param.symm.continuousAt (show q.symm 0 ∈ B.param.target by rw [h₂]; exact h)
    · exact q.symm.continuousAt h₁
  have he : B.param (B.param.symm y) = y := B.param.right_inv h
  have hd : HasFDerivAt (q ∘ B.param) (B.A (B.param.symm y)).toContinuousLinearMap
      ((B.param.symm ∘ q.symm) 0) := by
    rw [comp_apply, h₂]
    have hd := B.transition _ (B.param.map_target h) (show B.param (B.param.symm y) ∈ _
      by rw [he]; exact hy)
    rw [he] at hd
    exact hd
  apply HasFDerivAt.of_local_left_inverse hc hd
  have ht : Tendsto q.symm (𝓝 0) (𝓝 y) := h₀ ▸ q.tendsto_symm hq
  filter_upwards [q.eventually_right_inverse h₁, ht.eventually
    (B.param.eventually_right_inverse h)] with z hz hz'
  simp only [comp_apply,hz',hz]

omit [FiniteDimensional ℝ E] [BorelSpace E] [BorelSpace S] [BorelSpace Y] in
private theorem fixed_deriv {s : Set E} (hs : s ⊆ C.param.source)
    (hD : MapsTo C.param s (closedBall x r))
    (hB : MapsTo (f ∘ C.param) s B.param.target) {z : E} (hz : z ∈ s) :
    HasFDerivWithinAt (B.param.symm ∘ f ∘ C.param)
      ((B.A (B.param.symm (f (C.param z)))).symm.toContinuousLinearMap.comp
        ((P.T (C.param z)).toContinuousLinearMap.comp (C.A z).toContinuousLinearMap)) s z := by
  let u := C.param z
  let p := P.src u
  let q := P.dst (f u)
  have hu : u ∈ closedBall x r := hD hz
  have hp : 0 ∈ p.source := (P.source u hu).1
  have hp₀ : p 0 = u := (P.source u hu).2
  have hp₁ : p.symm u = 0 := hp₀ ▸ p.left_inv hp
  have hp₂ : u ∈ p.target := hp₀ ▸ p.map_source hp
  have hq : f u ∈ q.source := (P.target _).1
  have hq₀ : q (f u) = 0 := (P.target _).2
  have h₁ : HasFDerivAt (q ∘ f ∘ p) (P.T u).toContinuousLinearMap
      ((p.symm ∘ C.param) z) := by
    rw [show (p.symm ∘ C.param) z = 0 from hp₁]
    exact (P.deriv u hu).hasFDerivAt
  have h₂ : HasFDerivAt (B.param.symm ∘ q.symm)
      (B.A (B.param.symm (f u))).symm.toContinuousLinearMap
      (((q ∘ f ∘ p) ∘ (p.symm ∘ C.param)) z) := by
    rw [comp_apply, show (p.symm ∘ C.param) z = 0 from hp₁]
    simp only [comp_apply,hp₀,hq₀]
    exact P.target_transition B (hB hz) (mem_image_of_mem f hu)
  have hd := h₂.comp z (h₁.comp z (C.transition z (hs hz) hu))
  apply hd.hasFDerivWithinAt.congr_of_eventuallyEq
  · have hc := (P.cont u hu).comp ((C.param.continuousAt (hs hz)).continuousWithinAt) hD
    have ha := ((C.param.continuousAt (hs hz)).tendsto.eventually
      (p.eventually_right_inverse hp₂)).filter_mono (nhdsWithin_le_nhds (s := s))
    filter_upwards [ha, hc.tendsto.eventually (q.eventually_left_inverse hq)] with v hv hw
    simp only [comp_apply] at hw
    simp only [comp_apply,hv]
    exact congrArg B.param.symm hw.symm
  · simp only [comp_apply, show p (p.symm (C.param z)) = C.param z from p.right_inv hp₂,
      show q.symm (q (f (C.param z))) = f (C.param z) from q.left_inv hq]

variable [vol.IsAddHaarMeasure]

private theorem coordinate_area {s : Set E} (hm : MeasurableSet s) (hs : s ⊆ C.param.source)
    (hD : MapsTo C.param s (closedBall x r))
    (hB : MapsTo (f ∘ C.param) s B.param.target) (hi : InjOn f (C.param '' s))
    (w : Y → ℝ≥0∞) :
    (∫⁻ y in f '' (C.param '' s), w y ∂ν) =
      ∫⁻ u in C.param '' s, ENNReal.ofReal |(P.T u).toContinuousLinearMap.det| * w (f u) ∂σ := by
  let g := B.param.symm ∘ f ∘ C.param
  let A (z : E) := (B.A (g z)).symm.toContinuousLinearMap.comp
    ((P.T (C.param z)).toContinuousLinearMap.comp (C.A z).toContinuousLinearMap)
  have hd : ∀ z ∈ s, HasFDerivWithinAt g (A z) s z := fun _ hz => P.fixed_deriv C B hs hD hB hz
  have hg : InjOn g s := by
    intro z hz v hv h
    exact C.param.injOn (hs hz) (hs hv) (hi (mem_image_of_mem C.param hz)
      (mem_image_of_mem C.param hv) (B.param.symm.injOn (hB hz) (hB hv) h))
  have he (z) (hz : z ∈ s) : B.param (g z) = f (C.param z) := B.param.right_inv (hB hz)
  have ht : g '' s ⊆ B.param.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact B.param.map_target (hB hz)
  have hD' : MapsTo B.param (g '' s) (f '' closedBall x r) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [he z hz]
    exact mem_image_of_mem f (hD hz)
  have him : f '' (C.param '' s) = B.param '' (g '' s) := by
    rw [image_image, image_image]
    exact image_congr (fun z hz => (he z hz).symm)
  rw [him, B.integral (measurable_image_of_fderivWithin hm hd hg) ht hD',
    lintegral_image_eq_lintegral_abs_det_fderiv_mul vol hm hd hg, C.integral hm hs hD]
  apply setLIntegral_congr_fun hm
  intro z hz
  have hx := mem_image_of_mem g hz
  dsimp only
  rw [he z hz, C.density z (hs hz) (hD hz), B.density (g z) (ht hx) (hD' hx), ← mul_assoc,
    show ENNReal.ofReal |(A z).det| * ENNReal.ofReal |(B.A (g z)).toContinuousLinearMap.det| =
      _ from cancel_transition (C.A z) (B.A (g z)) (P.T (C.param z)), mul_assoc]

variable [ProperSpace S]

/-- The intrinsic formula inside a single pair of charts. -/
theorem local_area {t : Set S} (hm : MeasurableSet t) (hs : t ⊆ closedBall x r)
    (hC : t ⊆ C.param.target) (hB : MapsTo f t B.param.target) (hi : InjOn f t)
    (w : Y → ℝ≥0∞) :
    (∫⁻ y in f '' t, w y ∂ν) =
      ∫⁻ u in t, ENNReal.ofReal |(P.T u).toContinuousLinearMap.det| * w (f u) ∂σ := by
  let s := C.param.symm '' t
  have hm' : MeasurableSet s := hm.image_of_continuousOn_injOn
    (C.param.symm.continuousOn.mono hC) (C.param.symm.injOn.mono hC)
  have ht : s ⊆ C.param.source := by
    rintro _ ⟨u,hu,rfl⟩
    exact C.param.map_target (hC hu)
  have he : C.param '' s = t := by
    rw [show s = C.param.symm '' t from rfl, image_image]
    exact (image_congr (g := id) (fun u hu => C.param.right_inv (hC hu))).trans (image_id _)
  have hst : MapsTo C.param s t := fun z hz => he ▸ mem_image_of_mem C.param hz
  rw [← he]
  exact P.coordinate_area C B hm' ht (hst.mono_right hs) (hB.comp hst) (he.symm ▸ hi) w

/-- A cover of the domain and its image by normalized leaf charts gives
the change of variables formula for every injective Borel restriction.
Neither cover needs a uniform chart radius. -/
theorem area_of_charts
    (hC : ∀ u ∈ closedBall x r, ∃ c : DensityChart P.src (closedBall x r) vol σ,
      u ∈ c.param.target)
    (hB : ∀ y ∈ f '' closedBall x r,
      ∃ b : DensityChart (fun y => (P.dst y).symm) (f '' closedBall x r) vol ν,
        y ∈ b.param.target) : P.AreaFormula σ ν := by
  let D := closedBall x r
  let : Nonempty D := ⟨⟨x,mem_closedBall_self P.radius.le⟩⟩
  choose c hc using fun u : D => hC u u.property
  choose b hb using fun u : D => hB (f u) (mem_image_of_mem f u.property)
  have he (u : D) :
      (c u).param.target ∩ f ⁻¹' (b u).param.target ∈ 𝓝[D] u.val :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((c u).param.open_target.mem_nhds (hc u)))
      ((P.cont u u.property).preimage_mem_nhdsWithin ((b u).param.open_target.mem_nhds (hb u)))
  choose ε hε hU using fun u : D => Metric.mem_nhdsWithin_iff.mp (he u)
  let U (u : D) := ball u.val (ε u)
  obtain ⟨a,ha⟩ := (isCompact_closedBall x r).isLindelof.indexed_countable_subcover U
    (fun _ => isOpen_ball) (fun u hu => mem_iUnion.mpr ⟨⟨u,hu⟩,mem_ball_self (hε _)⟩)
  intro t ht hm hi w
  let V (n : ℕ) := t ∩ U (a n)
  let W := disjointed V
  have hs (n) : W n ⊆ t := (disjointed_le V n).trans inter_subset_left
  have hu (n) : W n ⊆ (c (a n)).param.target ∩ f ⁻¹' (b (a n)).param.target :=
    fun _ hz => hU (a n) ⟨(disjointed_le V n hz).2,ht (hs n hz)⟩
  have hW (n) : MeasurableSet (W n) := MeasurableSet.disjointed
    (f := V) (fun _ => hm.inter measurableSet_ball) n
  have hW' (n) : MeasurableSet (f '' W n) :=
    (hW n).image_of_continuousOn_injOn (P.cont.mono ((hs n).trans ht)) (hi.mono (hs n))
  have hd : Pairwise (Disjoint on (fun n => f '' W n)) := by
    intro i j hij
    apply disjoint_image_image
    intro u h₁ v h₂ huv
    have heq := hi (hs i h₁) (hs j h₂) huv
    exact disjoint_left.mp (disjoint_disjointed V hij) h₁ (heq.symm ▸ h₂)
  have hcov : (⋃ n, W n) = t := by
    rw [show W = disjointed V from rfl, iUnion_disjointed]
    exact (inter_iUnion _ _).symm.trans (inter_eq_self_of_subset_left (ht.trans ha))
  rw [← hcov,image_iUnion,lintegral_iUnion hW' hd,lintegral_iUnion hW (disjoint_disjointed V)]
  exact tsum_congr (fun n => P.local_area (c (a n)) (b (a n)) (hW n) ((hs n).trans ht)
    (fun _ hz => (hu n hz).1) (fun _ hz => (hu n hz).2) (hi.mono (hs n)) w)

end SmoothDisk
end OneSided
