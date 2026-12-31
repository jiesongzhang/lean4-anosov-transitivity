module

public import OneSided.BundleHolderProjector
public import OneSided.BundleHolderAlphaUniform
public import OneSided.BundleHolderAlphaRecurrence

/-!
# Hölder continuity of the Anosov projections for C¹ maps with Hölder derivative

One sufficiently large iterate gives a contraction factor for each axis.
We compare it with transport in a finite choice of charts and apply the
recurrence with a common Hölder exponent.
-/

@[expose] public section
open Manifold Bundle Filter Topology
open scoped NNReal ContDiff
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] {f g : M ≃ₜ M}
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {a : ℝ≥0}

variable [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
theorem cross_holder_alpha (hs : ∀ x, IsCompl (S x) (U x))
    (h : FrameAtlas.Estimates I g S U a) (hg : COneHolder I g)
    (C : LocalChoice (domain I)) :
    ∃ K α δ : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → cross (S x) (hs y) (carry I (C.c x) x y) ≤ K * dist x y ^ α := by
  obtain ⟨A,hA,hp⟩ := uniform_proj hs h (hg.c1)
  obtain ⟨B,δ,hB,hδ,hc⟩ := uniform_carry_holder C hg
  have hb := zero_le_one.trans hB
  have ha : (a : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.lt
  have hq : (a:ℝ)*a < 1 := (mul_le_of_le_one_right a.coe_nonneg ha.le).trans_lt ha
  let J (x y : M) := carry I (C.c x) x y
  let u (x y : M) := cross (S x) (hs y) (J x y)
  have hu (x y) (hd : dist x y < δ) : u x y ≤ A*B :=
    cross_bound (S x) (hs y) (J x y) hA hb (hp y) (hc x y hd).2.1
  have hj (x y) (hd : dist x y < δ) :
      u x y ≤ a*A*B*dist x y ^ B⁻¹ + (a:ℝ)*a*u (g x) (g y) :=
    cross_step (S := S x) (S₁ := S (g x)) (hs y) (hs (g y)) (J x y) (J (g x) (g y))
      (mfderiv I I g x) (mfderiv I I g y) hA hb a.coe_nonneg (Real.rpow_nonneg dist_nonneg _)
      (hp (g y)) (h.stable x) (fun v hv => (h.stable y v hv).1) (h.unstable y) (hc x y hd).2.2
  obtain ⟨K,α,hK,hα,hα',hk⟩ :=
    recurrence_holder g u (by positivity) hq hδ (by positivity) hB (by positivity)
      (inv_pos.mpr (zero_lt_one.trans_le hB)) (by simpa using inv_anti₀ zero_lt_one hB)
      (fun x y hd => (hc x y hd).1) hu hj
  exact ⟨K,α,δ,hK,hα,hα',hδ,hk⟩

theorem stable_angle_alpha (H₁ : AnosovSplitting I f S U) (hf : COneHolder I f) (p : M) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ t : M × M in 𝓝 (p,p),
        cross (S t.1) (H₁.split t.2) (carry I p t.1 t.2) ≤ K * dist t.1 t.2 ^ α := by
  obtain ⟨n,a,h⟩ := (H₁.powers (hf.c1.mdifferentiable one_ne_zero)).exists
  obtain ⟨C,hc⟩ := LocalChoice.centered (domain_nhds I) p
  obtain ⟨K,α,δ,hK,hα,hα',hδ,h⟩ := cross_holder_alpha H₁.split h (hf.iterate n) C
  refine ⟨K,α,hK,hα,hα',?_⟩
  have hd : ∀ᶠ t : M × M in 𝓝 (p,p), dist t.1 t.2 < δ :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hd,(continuous_fst.tendsto (p,p)).eventually hc] with t ht he
  have hy := h _ _ ht
  rwa [he] at hy

set_option backward.isDefEq.respectTransparency false in
theorem projector_holder_alpha (H₁ : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : COneHolder I f.symm) (p : M) :
    LocalHolder (projector H₁.split p) p := by
  obtain ⟨n,a,h⟩ := (H₁.powers (hf.c1.mdifferentiable one_ne_zero)).exists
  obtain ⟨A,hA,hp⟩ := uniform_proj H₁.split h ((hf.iterate n).c1)
  have H₂ := H₁.reverse (hf.c1.mdifferentiable one_ne_zero) (hi.c1.mdifferentiable one_ne_zero)
  obtain ⟨B,α,hB,hα,hα',hs⟩ := stable_angle_alpha H₁ hf p
  obtain ⟨C,β,hC,hβ,hβ',hu⟩ := stable_angle_alpha H₂ hi p
  obtain ⟨D,hD,hr⟩ := read_bound (mem_domain I p)
  obtain ⟨E,hE,hw⟩ := write_bound (mem_domain I p)
  have ht : ∀ᶠ t : M × M in 𝓝 (p,p), dist t.1 t.2 ≤ 1 :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually
      (eventually_le_nhds (by simp))
  refine ⟨D*(C*A+B*(1+A))*E,min α β,by positivity,lt_min hα hβ,
    (min_le_left _ _).trans hα',?_⟩
  filter_upwards [hs,hu,ht,prod_mem_nhds (domain_nhds I p) (domain_nhds I p),
    (continuous_snd.tendsto (p,p)).eventually hr,(continuous_fst.tendsto (p,p)).eventually hw]
    with t hs' hu' hd hm hr' hw'
  rw [dist_eq_norm]
  exact coord_bound (H₁.split t.1) (H₁.split t.2)
    (read I p t.1) (write I p t.1) (read I p t.2) (write I p t.2)
    (read_write hm.1) (read_write hm.2) hA hB hC (by positivity) (hp t.1)
    (hs'.trans (mul_le_mul_of_nonneg_left
      (rpow_mono_small dist_nonneg hd (lt_min hα hβ) (min_le_left _ _)) hB))
    (hu'.trans (mul_le_mul_of_nonneg_left
      (rpow_mono_small dist_nonneg hd (lt_min hα hβ) (min_le_right _ _)) hC)) hr' hw'

end OneSided.BundleHolder


