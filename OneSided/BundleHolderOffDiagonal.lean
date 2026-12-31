module

public import OneSided.BundleHolderUniform
public import OneSided.BundleHolderStep
public import OneSided.StablePowers
public import OneSided.ReverseSplitting

/-!
# Hölder control of the angle between nearby invariant spaces

The proof uses neither continuity of the splitting nor a separate
lower bound for the angle between its two summands.
-/

@[expose] public section
open Manifold Bundle Filter Topology
open scoped NNReal
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] {f g : M ≃ₜ M}
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {a : ℝ≥0}

theorem uniform_proj (hs : ∀ x, IsCompl (S x) (U x))
    (h : FrameAtlas.Estimates I g S U a) (hg : ContMDiff I I 1 g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x v, ‖proj (hs x).symm v‖ ≤ A * ‖v‖ := by
  obtain ⟨L,hL,hl⟩ := stableSpace.uniform_bound hg
  have h₁ : (a : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.lt
  have hd : 0 < 1-(a:ℝ)*a :=
    sub_pos.mpr ((mul_le_of_le_one_right a.coe_nonneg h₁.le).trans_lt h₁)
  have hL' := zero_lt_one.trans_le hL
  exact ⟨a * (L+a) / (1-(a:ℝ)*a),by positivity,fun x =>
    proj_bound (hs x) a.coe_nonneg h₁ (hl x) (fun v hv => (h.stable x v hv).2)
      (fun v hv => (h.unstable x v hv).2)⟩

variable [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
theorem cross_holder (hs : ∀ x, IsCompl (S x) (U x))
    (h : FrameAtlas.Estimates I g S U a) (hg : ContMDiff I I 2 g)
    (C : LocalChoice (domain I)) :
    ∃ K α δ : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → cross (S x) (hs y) (carry I (C.c x) x y) ≤ K * dist x y ^ α := by
  obtain ⟨A,hA,hp⟩ := uniform_proj hs h (hg.of_le one_le_two)
  obtain ⟨B,δ,hB,hδ,hc⟩ := uniform_carry C hg
  have hb := zero_le_one.trans hB
  have ha : (a : ℝ) < 1 := NNReal.coe_lt_coe.mpr h.lt
  have hq : (a:ℝ)*a < 1 := (mul_le_of_le_one_right a.coe_nonneg ha.le).trans_lt ha
  let J (x y : M) := carry I (C.c x) x y
  let u (x y : M) := cross (S x) (hs y) (J x y)
  have hu (x y) (hd : dist x y < δ) : u x y ≤ A*B :=
    cross_bound (S x) (hs y) (J x y) hA hb (hp y) (hc x y hd).2.1
  have hj (x y) (hd : dist x y < δ) :
      u x y ≤ a*A*B*dist x y + (a:ℝ)*a*u (g x) (g y) :=
    cross_step (S := S x) (S₁ := S (g x)) (hs y) (hs (g y)) (J x y) (J (g x) (g y))
      (mfderiv I I g x) (mfderiv I I g y) hA hb a.coe_nonneg dist_nonneg
      (hp (g y)) (h.stable x) (fun v hv => (h.stable y v hv).1) (h.unstable y) (hc x y hd).2.2
  obtain ⟨K,α,hK,hα,hα',hk⟩ :=
    recurrence g u (by positivity) hq hδ (by positivity) hB (by positivity)
      (fun x y hd => (hc x y hd).1) hu hj
  exact ⟨K,α,δ,hK,hα,hα',hδ,hk⟩

theorem stable_angle (H₁ : AnosovSplitting I f S U) (hf : ContMDiff I I 2 f) (p : M) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ t : M × M in 𝓝 (p,p),
        cross (S t.1) (H₁.split t.2) (carry I p t.1 t.2) ≤ K * dist t.1 t.2 ^ α := by
  obtain ⟨n,a,h⟩ := (H₁.powers (hf.mdifferentiable (by norm_num))).exists
  obtain ⟨C,hc⟩ := LocalChoice.centered (domain_nhds I) p
  obtain ⟨K,α,δ,hK,hα,hα',hδ,h⟩ := cross_holder H₁.split h (hf.iterate n) C
  refine ⟨K,α,hK,hα,hα',?_⟩
  have hd : ∀ᶠ t : M × M in 𝓝 (p,p), dist t.1 t.2 < δ :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hd,(continuous_fst.tendsto (p,p)).eventually hc] with t ht he
  have hy := h _ _ ht
  rwa [he] at hy

end OneSided.BundleHolder

