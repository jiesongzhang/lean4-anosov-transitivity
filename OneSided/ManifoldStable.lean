module

public import OneSided.ManifoldDerivative
public import OneSided.StableTangent

/-!
# Stable tangent vectors detected by forward contraction

The definition of the stable vectors uses only the Riemannian norms
of the actual tangent iterates. The horizontal subspace contracts, and
a nonzero vertical component rules out convergence to zero.
-/

@[expose] public section

open Manifold Filter Topology Function Bundle Set
open scoped ContDiff NNReal

namespace OneSided

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M}

/-- The stable directions are defined independently of any chart. -/
def stableVectors (f : M ≃ₜ M) (x : M) : Set (TangentSpace I x) :=
  {v | Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 0)}

/-- Compare the stretching of any two stable vectors at the same
point over the same time. The formulation works also for zero vectors. -/
def StableRate (f : M ≃ₜ M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : M,
    ∀ u ∈ stableVectors I f x, ∀ v ∈ stableVectors I f x,
      ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
        Real.exp (ε*n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)

namespace BlockCharts

variable (B : BlockCharts f E V)

def HorizontalNorm : Prop :=
  ∀ x (u : E), ‖B.tangent I x (u,0)‖ = ‖u‖

omit [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem horizontal_decay (x : M) (u : E) (n : ℕ) :
    ‖segment f B.stable n x u‖ ≤ (B.a : ℝ)^n * ‖u‖ := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    have h : ‖(B.stable (f^[n] x)).toContinuousLinearMap‖ ≤ B.a :=
      (B.germ (f^[n] x)).self_of_nhds.1
    rw [pow_succ',mul_assoc]
    exact ((B.stable (f^[n] x)).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul h ih (norm_nonneg _) B.a.coe_nonneg)

variable {I} (hf : MDifferentiable I I f)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)
    (hm : B.HorizontalNorm I)

include hf hc hm

theorem stable_horizontal (x : M) (u : E) :
    B.tangent I x (u,0) ∈ stableVectors I f x := by
  have ha : (B.a : ℝ) < 1 := NNReal.coe_lt_one.mpr
    ((le_add_of_nonneg_right B.tolerance.le).trans_lt B.lt)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one B.a.coe_nonneg ha).mul_const ‖u‖
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [B.tangent_horizontal hf hc,hm]
  exact B.horizontal_decay x u n

/-- The full characterization only needs a lower bound in the
coordinate tangent map and that it covers each tangent space. -/
theorem stableVectors_eq (hs : ∀ x, Surjective (B.tangent I x))
    {K : ℝ} (hb : ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖) (x : M) :
    stableVectors I f x = range (fun u : E => B.tangent I x (u,0)) := by
  ext w
  constructor
  · intro hw
    obtain ⟨⟨u,v⟩,rfl⟩ := hs x w
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x (B.tangent I x (u,v))‖)
      atTop (𝓝 0) at hw
    have ht := hw.const_mul K
    rw [mul_zero] at ht
    have hz : ‖v‖ ≤ 0 := by
      apply ge_of_tendsto ht
      filter_upwards with n
      obtain ⟨L,hL,he⟩ := B.vertical_derivative x n
      rw [B.tangent_iterate hf hc,hL.hasFDerivAt.fderiv]
      exact (he (u,v)).trans ((norm_snd_le _).trans (hb _ _))
    rw [norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))]
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact B.stable_horizontal hf hc hm x u

end BlockCharts
end OneSided
