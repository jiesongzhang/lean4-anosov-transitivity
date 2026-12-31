module

public import OneSided.BundleHolderAlphaRanks
public import OneSided.BundleHolderAlphaLipschitz
public import OneSided.RankOneDistortion

/-!
# Positive stable and unstable rank

A nontrivial compact connected manifold cannot have its entire tangent
space uniformly contracted by a diffeomorphism. A large iterate would
be a strict contraction of its Riemannian distance and still be onto.
This argument works for a continuous metric and C¹ dynamics.
-/

@[expose] public section
open Manifold Bundle Filter Topology Module
open scoped NNReal
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [PreconnectedSpace M] {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include A hf hi

theorem expanding_rank_pos [CompactSpace M] [Nontrivial M] (x : M) :
    0 < finrank ℝ (U x) := by
  by_contra! hx
  have ht (y : M) : S y = ⊤ := by
    have hu : U y = ⊥ := Submodule.finrank_eq_zero.mp
      ((A.constant_ranks_c1 hf hi x y).2.symm.trans (Nat.eq_zero_of_le_zero hx))
    simpa only [hu,sup_bot_eq] using (A.split y).sup_eq_top
  obtain ⟨C,q,hC,hq,hq',h⟩ := A.bounds
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const zero_lt_one).exists
  let K : ℝ≥0 := ⟨C*q^n,by positivity⟩
  have hk : 0 < K := NNReal.coe_pos.mp (show (0 : ℝ) < C*q^n by positivity)
  apply BundleMetric.no_uniform_shrink (hf.iterate n) (f.surjective.iterate n)
    hk (NNReal.coe_lt_one.mp hn)
  intro y v
  exact (h n y).1 v (by rw [ht]; exact Submodule.mem_top)

theorem ranks_pos [CompactSpace M] [Nontrivial M] (x : M) :
    0 < finrank ℝ (S x) ∧ 0 < finrank ℝ (U x) := by
  have B := A.reverse (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)
  exact ⟨B.expanding_rank_pos hi hf x,A.expanding_rank_pos hf hi x⟩

theorem equation11_of_line_at (x : M) (hx : finrank ℝ (S x) = 1) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) :=
by
  have : Nonempty M := ⟨x⟩
  exact A.equation11_line (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)
    (fun y => (A.constant_ranks_c1 hf hi y x).1.trans hx)

end OneSided.AnosovSplitting
