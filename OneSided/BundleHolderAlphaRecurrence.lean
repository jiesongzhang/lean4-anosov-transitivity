module

public import OneSided.BundleHolderRecurrence
public import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Recurrence with Hölder forcing

Taking the power θ of the metric makes the additive error Lipschitz.
The resulting Hölder exponent for the original metric is θ times the
exponent obtained for the transformed metric.
-/

@[expose] public section
namespace OneSided.BundleHolder

theorem recurrence_holder {X : Type*} [MetricSpace X] (f : X → X) (u : X → X → ℝ)
    {q δ K L B θ : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hlip : ∀ x y, dist x y < δ → dist (f x) (f y) ≤ L * dist x y)
    (hb : ∀ x y, dist x y < δ → u x y ≤ K)
    (hs : ∀ x y, dist x y < δ → u x y ≤ B * dist x y ^ θ + q * u (f x) (f y)) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ x y, dist x y < δ → u x y ≤ C * dist x y ^ α := by
  let Y := Metric.Snowflaking X θ hθ hθ'
  let F : Y → Y := fun y => ⟨f y.val⟩
  let U : Y → Y → ℝ := fun x y => u x.val y.val
  have he (x y : Y) : dist x y < δ^θ ↔ dist x.val y.val < δ :=
    Real.rpow_lt_rpow_iff dist_nonneg hδ.le hθ
  have hl (x y : Y) (h : dist x y < δ^θ) : dist (F x) (F y) ≤ L^θ * dist x y := by
    change dist (f x.val) (f y.val)^θ ≤ L^θ * dist x.val y.val^θ
    rw [← Real.mul_rpow (zero_le_one.trans hL) dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg (hlip _ _ ((he x y).mp h)) hθ.le
  obtain ⟨C,α,hC,hα,hα',h⟩ := recurrence F U hq hq' (Real.rpow_pos_of_pos hδ θ) hK
    (Real.one_le_rpow hL hθ.le) hB hl
    (fun x y h => hb _ _ ((he x y).mp h)) (fun x y h => hs _ _ ((he x y).mp h))
  refine ⟨C,θ*α,hC,mul_pos hθ hα,(mul_le_of_le_one_right hθ.le hα').trans hθ',?_⟩
  intro x y hd
  rw [Real.rpow_mul dist_nonneg]
  exact h ⟨x⟩ ⟨y⟩ ((he ⟨x⟩ ⟨y⟩).mpr hd)

end OneSided.BundleHolder
