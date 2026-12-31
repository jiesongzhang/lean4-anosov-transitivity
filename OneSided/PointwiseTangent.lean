module

public import OneSided.Pointwise
public import OneSided.RiemannianTransitivity

/-!
# Pointwise tests on the contracting tangent spaces

One good length at each point for each tolerance suffices for the
uniform limit in equation (1.1). Equivalently one may test the lower
limit of the distortion exponents separately at each point. The
condition numbers below use the actual tangent iterates restricted
to the subspaces of vectors which decay under forward iteration.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set Module
namespace OneSided

namespace Cocycle

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → M} (C : Cocycle f E)

private theorem distortion_zero [Subsingleton E] (T : E ≃L[ℝ] E) : distortion T = 0 := by
  have he : T.toContinuousLinearMap = 0 := by
    ext x
    exact Subsingleton.elim _ _
  rw [distortion,he,norm_zero,zero_mul]

variable [CompactSpace M]

/-- Pointwise convergence follows by comparison with the uniform
bound. In the zero space the real logarithm of zero is zero. -/
theorem pointwise_rate_of_equation11 (h : C.Equation11) (x : M) :
    Tendsto (fun n : ℕ => C.logDist n x / (n : ℝ)) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with ht | ht
  · simp only [logDist,distortion_zero,Real.log_zero,zero_div]
    exact tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun n => div_nonneg (Real.log_nonneg (distortion_ge_one _)) (Nat.cast_nonneg _)
  · exact fun n => div_le_div_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) (C.le_Ks n x))
      (Nat.cast_nonneg _)

/-- A positive good length may depend on both the point and the
tolerance. No sequence of common times needs to be chosen. -/
theorem equation11_iff_local_lengths [Nonempty M] :
    C.Equation11 ↔ ∀ x, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ C.logDist n x < ε * n := by
  constructor
  · intro h x ε hε
    obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop 0).and
      ((C.pointwise_rate_of_equation11 h x).eventually_lt_const hε)).exists
    exact ⟨n,hn,(div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hu⟩
  intro h
  rcases subsingleton_or_nontrivial E with ht | ht
  · have hz (n) : C.Ks n = 0 := by
      obtain ⟨x,hx⟩ := C.Ks_attained n
      exact hx.trans (distortion_zero _)
    simp only [Equation11,hz,Real.log_zero,zero_div]
    exact tendsto_const_nhds
  exact C.equation11_of_local_lengths h

/-- The logarithmic exponents are bounded above, so the ordinary
real-valued lower limit detects arbitrarily late small values. -/
theorem pointwise_rate_bounded (x : M) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => C.logDist n x / (n : ℝ)) := by
  rcases subsingleton_or_nontrivial E with ht | ht
  · apply isBoundedUnder_of_eventually_le (a := 0)
    exact Eventually.of_forall fun n => by simp [logDist,distortion_zero]
  have h (n : ℕ) : C.logDist n x ≤ Real.log (C.Ks 1) * n := by
    induction n with
    | zero => simp only [C.log_zero,Nat.cast_zero,mul_zero,le_refl]
    | succ n ih =>
      have hb : C.logDist 1 (f^[n] x) ≤ Real.log (C.Ks 1) :=
        Real.log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) (C.le_Ks _ _)
      exact (C.subadd n 1 x).trans ((add_le_add ih hb).trans_eq
        (by rw [Nat.cast_succ,mul_add,mul_one]))
  apply isBoundedUnder_of_eventually_le (a := Real.log (C.Ks 1))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (h n)

theorem equation11_iff_pointwise_liminf [Nonempty M] : C.Equation11 ↔
    ∀ x, liminf (fun n : ℕ => C.logDist n x / (n : ℝ)) atTop = 0 := by
  refine ⟨fun h x => (C.pointwise_rate_of_equation11 h x).liminf_eq,fun h => ?_⟩
  apply C.equation11_iff_local_lengths.mpr
  intro x ε hε
  have hf := frequently_lt_of_liminf_lt (C.pointwise_rate_bounded x).isCoboundedUnder_ge
    ((h x).trans_lt hε)
  obtain ⟨n,hu,hn⟩ := (hf.and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨n,hn,(div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hu⟩

end Cocycle

namespace BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)
    (hc : B.LocalCoordinates I) (hm : B.HorizontalNorm I)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include G hc hm hf

/-- The dimension of the actual contracting tangent space at any
one point identifies the dimension of the horizontal model. -/
theorem stable_finrank (x : M) : finrank ℝ (stableSpace I f x) = finrank ℝ E := by
  have m := B.horizontal_of_tangent I (fun z => (hc.center z).contMDiffAt) hm
  have hd := fun z => (hc.center z).mdifferentiableAt one_ne_zero
  obtain ⟨_,_,hb⟩ := B.tangent_lower hd ((G.settings m).uniform_horizontal G)
  exact (B.stableCoordinates (hf.mdifferentiable one_ne_zero) hd hm
    (B.tangent_surj hc.dimension hb) hb x).toLinearEquiv.finrank_eq.symm

/-- The one-dimensional case only needs a test at one point. -/
theorem transitive_of_stable_line_at (x : M) (h : finrank ℝ (stableSpace I f x) = 1) :
    Transitive f :=
  B.transitive_of_stable_line G hc hm hf ((B.stable_finrank G hc hm hf x).symm.trans h)

/-- A local length for every tolerance at every point characterizes
the uniform limit on the actual contracting tangent bundle. -/
theorem equation11_iff_local_lengths :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) ↔
      ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
        Real.log (FiberCocycle.condition (stableSpace.restriction
          (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) < ε * n := by
  have m := B.horizontal_of_tangent I (fun z => (hc.center z).contMDiffAt) hm
  have hd := fun z => (hc.center z).mdifferentiableAt one_ne_zero
  let D := G.settings m
  rw [G.rate_iff m hc.dimension _ _ hd,← B.equation11_iff J D.regular,
    Cocycle.equation11_iff_local_lengths]
  simp only [G.distortion_eq m hc.dimension _ _ hd,B.stableDerivative_eq]
  rfl

/-- Arbitrarily late short-growth blocks may occur at unrelated
times at different points. -/
theorem equation11_iff_pointwise_liminf :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) ↔
      ∀ x : M, liminf (fun n : ℕ => Real.log (FiberCocycle.condition
        (stableSpace.restriction (hf.mdifferentiable one_ne_zero)
          (hi.mdifferentiable one_ne_zero) n x)) / (n : ℝ)) atTop = 0 := by
  have m := B.horizontal_of_tangent I (fun z => (hc.center z).contMDiffAt) hm
  have hd := fun z => (hc.center z).mdifferentiableAt one_ne_zero
  let D := G.settings m
  rw [G.rate_iff m hc.dimension _ _ hd,← B.equation11_iff J D.regular,
    Cocycle.equation11_iff_pointwise_liminf]
  simp only [G.distortion_eq m hc.dimension _ _ hd,B.stableDerivative_eq]
  rfl

theorem transitive_of_local_lengths
    (h : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) < ε * n) :
    Transitive f :=
  B.transitive_of_riemannian G hc hm hf hi
    ((B.equation11_iff_local_lengths G hc hm hf hi).mpr h)

theorem transitive_of_pointwise_liminf
    (h : ∀ x : M, liminf (fun n : ℕ => Real.log (FiberCocycle.condition
      (stableSpace.restriction (hf.mdifferentiable one_ne_zero)
        (hi.mdifferentiable one_ne_zero) n x)) / (n : ℝ)) atTop = 0) :
    Transitive f :=
  B.transitive_of_riemannian G hc hm hf hi
    ((B.equation11_iff_pointwise_liminf G hc hm hf hi).mpr h)

omit [FiniteDimensional ℝ W]

/-- Forward-only test using actual contracting vectors. The length
depends on the base point and tolerance and must work for all pairs
of stable vectors at that point. There is no bound on the size of
the chosen length and no differentiability requirement on the inverse. -/
theorem transitive_of_local_stretch
    (h : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ stableVectors I f x, ∀ v ∈ stableVectors I f x,
        ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
          Real.exp (ε*n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)) :
    Transitive f := by
  have m := B.horizontal_of_tangent I (fun z => (hc.center z).contMDiffAt) hm
  let D := G.settings m
  have h₁ := hf.mdifferentiable one_ne_zero
  have h₂ := fun z => (hc.center z).mdifferentiableAt one_ne_zero
  apply B.transitive_of_local_charts G m (hc.strict hf)
  apply (B.equation11_iff J D.regular).mp
  apply D.derivative.equation11_iff_local_lengths.mpr
  intro x ε hε
  obtain ⟨n,hn,hu⟩ := h x (ε/2) (half_pos hε)
  have hd : distortion (segment f B.stable n x) ≤ Real.exp (ε/2*n) := by
    apply (distortion_le_iff_stretch _ (Real.exp_pos _).le).mpr
    intro u v
    have hv := hu _ (B.stable_horizontal h₁ h₂ hm x u) _ (B.stable_horizontal h₁ h₂ hm x v)
    rw [B.tangent_horizontal h₁ h₂,B.tangent_horizontal h₁ h₂,hm,hm,hm,hm] at hv
    exact hv
  refine ⟨n,hn,?_⟩
  change Real.log (distortion (segment f B.stable n x)) < ε * n
  rcases subsingleton_or_nontrivial E with ht | ht
  · rw [Cocycle.distortion_zero,Real.log_zero]
    exact mul_pos hε (Nat.cast_pos.mpr hn)
  exact ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (distortion_ge_one _))).mpr hd).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hε) (Nat.cast_pos.mpr hn))

end BlockCharts
end OneSided
