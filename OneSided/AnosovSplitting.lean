module

public import OneSided.FrameSplitting

/-!
# Hyperbolicity on the Riemannian tangent spaces

A complementary invariant splitting with the usual exponential
estimates determines its stable subspaces uniquely. The estimates
give one-step contraction and expansion for all sufficiently large
powers, without changing the metric or assuming a pinching inequality.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology Set
open scoped NNReal
namespace OneSided

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- The unstable estimate is written on the forward image of a
vector, equivalently a backward contraction bound there. -/
structure AnosovSplitting (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (f : M ≃ₜ M) (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop where
  split : ∀ x, IsCompl (S x) (U x)
  stable : ∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x)
  unstable : ∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x)
  bounds : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (n : ℕ) (x : M),
    (∀ v ∈ S x, ‖mfderiv I I (f^[n]) x v‖ ≤ C * q^n * ‖v‖) ∧
    (∀ v ∈ U x, ‖v‖ ≤ C * q^n * ‖mfderiv I I (f^[n]) x v‖)

namespace AnosovSplitting

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem maps_iterate (hf : MDifferentiable I I f)
    (h : ∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x))
    (n : ℕ) (x : M) (v : TangentSpace I x) (hv : v ∈ S x) :
    mfderiv I I (f^[n]) x v ∈ S (f^[n] x) := by
  induction n with
  | zero =>
    rw [iterate_zero,mfderiv_id]
    exact hv
  | succ n ih =>
    rw [iterate_succ',mfderiv_comp_apply x (hf _) (BlockCharts.mdiff_iterate I hf n x)]
    exact h _ _ ih

variable (H₁ : AnosovSplitting I f S U)
include H₁

theorem powers (hf : MDifferentiable I I f) :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℝ≥0, FrameAtlas.Estimates I (power f n) S U a := by
  obtain ⟨C,q,hC,hq,hq',h⟩ := H₁.bounds
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const zero_lt_one] with n hn
  refine ⟨⟨C*q^n,by positivity⟩,NNReal.coe_lt_coe.mp hn,?_,?_⟩
  · exact fun x v hv => ⟨maps_iterate hf H₁.stable n x v hv,(h n x).1 v hv⟩
  · exact fun x v hv => ⟨maps_iterate hf H₁.unstable n x v hv,(h n x).2 v hv⟩

theorem stable_eq (x : M) : S x = stableSpace I f x := by
  obtain ⟨C,q,_,hq,hq',h⟩ := H₁.bounds
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  rw [mul_zero] at hl
  have hs : S x ≤ stableSpace I f x := by
    intro v hv
    have ht := hl.mul_const ‖v‖
    rw [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => (h n x).1 v hv)
  apply le_antisymm hs
  intro v hv
  have hm : v ∈ S x ⊔ U x := by rw [(H₁.split x).sup_eq_top]; exact Submodule.mem_top
  obtain ⟨s,hs',u,hu,e⟩ := Submodule.mem_sup.mp hm
  have hz : u ∈ stableSpace I f x := by
    rw [← e] at hv
    exact (stableSpace I f x).add_mem_iff_right (hs hs') |>.mp hv
  change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x u‖) atTop (𝓝 0) at hz
  have ht := hl.mul hz
  rw [mul_zero] at ht
  have hu' : ‖u‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall (fun n => (h n x).2 u hu))
  rwa [← e,norm_le_zero_iff.mp hu',add_zero]

end AnosovSplitting
end OneSided
