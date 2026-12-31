module

public import OneSided.DiskArea

/-!
# Comparing coordinate Dirichlet energy with intrinsic energy

The mean inequality uses one fixed parametrization of a ball. The
intrinsic cutoff measure instead uses charts centered at the point
where the derivative is evaluated. An invertible chart transition
compares the two, with no a priori differentiability assumption on the
cutoff and no measurability assumption on its pointwise derivative in
moving frames.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : S} {r : ℝ} {g : S → Y} {d : ℕ}
  {C : Set E} {B : Set Y} {σ : E → Y} {f : E → ℝ} {a L : ℝ}

namespace SmoothDisk

variable (P : SmoothDisk d E x r g)

/-- The direction of the chart transition is chosen so that
differentiability of the coordinate extension implies differentiability
in the centered chart. At all other points its derivative is zero. -/
theorem mean_slope {z : E} (hC : IsOpen C) (hz : z ∈ C)
    (hf : EqOn f (P.cutoff ∘ σ) C)
    {u : (Fin d → ℝ) → E} {T : (Fin d → ℝ) ≃L[ℝ] E}
    (hu : u 0 = z) (hd : HasFDerivAt u T.toContinuousLinearMap 0)
    (hT : ‖T.symm.toContinuousLinearMap‖ ≤ L)
    (ht : (σ ∘ u) =ᶠ[𝓝 0] P.chart (σ z)) :
    ‖fderiv ℝ f z‖ ≤ L * chartSlope P.chart P.cutoff (σ z) := by
  by_cases h : DifferentiableAt ℝ f z
  · have he : P.cutoff ∘ P.chart (σ z) =ᶠ[𝓝 0] f ∘ u := by
      have h₀ : u 0 ∈ C := hu.symm ▸ hz
      filter_upwards [hd.continuousAt.tendsto.eventually (hC.eventually_mem h₀),ht] with v hv hv'
      change P.cutoff (P.chart (σ z) v) = f (u v)
      rw [← hv',hf hv]
      rfl
    have h₁ : HasFDerivAt f (fderiv ℝ f z) (u 0) := by rw [hu]; exact h.hasFDerivAt
    have h₂ := (h₁.comp 0 hd).congr_of_eventuallyEq he
    let D := fderiv ℝ (P.cutoff ∘ P.chart (σ z)) 0
    have h₃ : fderiv ℝ f z = D.comp T.symm.toContinuousLinearMap := by
      unfold D
      rw [h₂.fderiv]
      ext v
      exact congrArg (fderiv ℝ f z) (T.apply_symm_apply v).symm
    rw [h₃,mul_comm]
    exact (D.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
  · rw [fderiv_zero_of_not_differentiableAt h, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hT) (norm_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Y] [BorelSpace Y] {vol : Measure E} {ν : Measure Y}

/-- Lower coordinate density transfers an arbitrary nonnegative weight. -/
theorem lower_integral (hC : MeasurableSet C) (hc : ContinuousOn σ C)
    (hi : InjOn σ C) (hm : MapsTo σ C B)
    (hvol : ∀ s ⊆ C, MeasurableSet s → ENNReal.ofReal a * vol s ≤ ν (σ '' s))
    (w : Y → ℝ≥0∞) :
    ENNReal.ofReal a * (∫⁻ z in C, w (σ z) ∂vol) ≤ ∫⁻ y in B, w y ∂ν := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have he := ContinuousOn.measurableEmbedding hC hc hi
  have hv := MeasurableEmbedding.subtype_coe hC
  have hh : ENNReal.ofReal a • vol.comap (Subtype.val : C → E) ≤ ν.comap (C.domRestrict σ) := by
    apply Measure.le_iff.mpr
    intro s hs
    have ht : Subtype.val '' s ⊆ C := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have hu := hvol _ ht (hv.measurableSet_image.mpr hs)
    rw [image_image] at hu
    rw [smul_apply, hv.comap_apply, he.comap_apply]
    exact hu
  apply le_trans _ (lintegral_mono' (Measure.restrict_mono hm.image_subset le_rfl) (le_refl w))
  have hl := lintegral_mono' hh (le_refl (fun z : C => w (σ z.val)))
  rw [lintegral_smul_measure, ← hv.lintegral_map (fun z => w (σ z)), hv.map_comap,
    Subtype.range_coe] at hl
  rw [← Set.range_domRestrict, ← he.map_comap, he.lintegral_map]
  exact hl

/-- Critical energy of a fixed-chart extension in an open coordinate
region C, measured by the actual intrinsic energy on B. -/
theorem mean_energy (hC : IsOpen C) (hB : MeasurableSet B) (hc : ContinuousOn σ C)
    (hi : InjOn σ C) (hm : MapsTo σ C B) (ha : 0 < a)
    (hvol : ∀ s ⊆ C, MeasurableSet s → ENNReal.ofReal a * vol s ≤ ν (σ '' s))
    (hf : EqOn f (P.cutoff ∘ σ) C)
    (ht : ∀ z ∈ C, ∃ (u : (Fin d → ℝ) → E) (T : (Fin d → ℝ) ≃L[ℝ] E),
      u 0 = z ∧ HasFDerivAt u T.toContinuousLinearMap 0 ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ L ∧ (σ ∘ u) =ᶠ[𝓝 0] P.chart (σ z)) :
    (∫⁻ z in C, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ d) ∂vol) ≤
      ENNReal.ofReal (L ^ d / a) * P.energy ν B := by
  let w (y) := ENNReal.ofReal (chartSlope P.chart P.cutoff y ^ d)
  rw [energy, withDensity_apply _ hB]
  apply le_trans _ (mul_le_mul_right (lower_integral hC.measurableSet hc hi hm hvol w) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hC.measurableSet
  intro z hz
  obtain ⟨u,T,hu,hd,hT,ht'⟩ := ht z hz
  have h₁ := P.mean_slope hC hz hf hu hd hT ht'
  apply (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h₁ d)).trans
  have hL : 0 ≤ L := (norm_nonneg _).trans hT
  dsimp only [w]
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hL _), ← mul_assoc,
    ENNReal.ofReal_div_of_pos ha, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top]

end SmoothDisk
end OneSided
