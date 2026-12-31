module

public import OneSided.BundleHolderOffDiagonal
public import OneSided.BundleHolderCompare

/-!
# Hölder regularity of the invariant projections

Forward and backward transport estimates give the two components
needed to compare the splitting projections. All estimates are between
two varying points in a neighborhood of the fixed center.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] {f : M ≃ₜ M}
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

def projector (hs : ∀ x, IsCompl (S x) (U x)) (p y : M) : W →L[ℝ] W :=
  coord (hs y) (read I p y) (write I p y)

set_option backward.isDefEq.respectTransparency false in
theorem projector_holder (H₁ : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm) (p : M) :
    LocalHolder (projector H₁.split p) p := by
  obtain ⟨n,a,h⟩ := (H₁.powers (hf.mdifferentiable (by norm_num))).exists
  obtain ⟨A,hA,hp⟩ := uniform_proj H₁.split h ((hf.iterate n).of_le one_le_two)
  have H₂ := H₁.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  obtain ⟨B,α,hB,hα,hα',hs⟩ := stable_angle H₁ hf p
  obtain ⟨C,β,hC,hβ,hβ',hu⟩ := stable_angle H₂ hi p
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

