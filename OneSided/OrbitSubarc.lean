module

public import OneSided.OrbitLimits
public import Mathlib.Tactic.Ring

/-!
# Subarcs of paths with contracting forward images

An affine change of parameter preserves every forward bound, multiplied
by the length of the parameter interval. Either orientation is allowed.
-/

@[expose] public section

open Set Metric Function unitInterval Filter Topology
namespace OneSided.OrbitPath

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {x y : M} {θ L : ℝ} {c : I → M}

/-- The same bound controls every rescaled subarc, including the constant one. -/
theorem subarc (h : OrbitPath g θ L x y c) (a b : I) :
    Reach g θ (L * dist a b) (c a) (c b) := by
  refine ⟨c ∘ Icc.convexComb a b, by simp, by simp, ?_⟩
  intro n s t
  apply (h.2.2 n (Icc.convexComb a b s) (Icc.convexComb a b t)).trans
  have scale : dist (Icc.convexComb a b s) (Icc.convexComb a b t) =
      dist a b * dist s t := by
    simp only [Subtype.dist_eq, Real.dist_eq, Icc.coe_convexComb]
    rw [abs_sub_comm (a : ℝ), ← abs_mul]
    congr 1
    ring
  rw [scale]
  exact le_of_eq (by ring)

/-- All points of an admissible path are forward asymptotic to its initial point. -/
theorem asymptotic (h : OrbitPath g θ L x y c) (hθ : 0 ≤ θ) (hθ' : θ < 1) (t : I) :
    Asymptotic g (c t) x := by
  have ht : Tendsto (fun n : ℕ => θ ^ n * L * dist t 0) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ').mul_const L).mul_const (dist t 0)
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  simpa only [h.1] using h.2.2 n t 0

end OneSided.OrbitPath
