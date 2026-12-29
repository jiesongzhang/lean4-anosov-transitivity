module

public import OneSided.BlockCharts

/-!
# Expansivity in moving boxes

If an orbit stays close to a reference orbit for all integer times,
lift it into the boxes centered on the reference orbit. Both the lifts
and the chart centers solve the same cross equations with zero residual.
Uniqueness gives equality, independently of the chart constants.
-/

@[expose] public section

open Metric
namespace OneSided

variable {M S U : Type} [MetricSpace M] {g : M ≃ₜ M}

theorem CrossCharts.expansive [MetricSpace S] [MetricSpace U]
    [BoundedSpace S] [BoundedSpace U] (C : CrossCharts g S U) :
    Dynamics.IsTwoSidedExpansiveWith (C.ρ / 2) g := by
  refine ⟨half_pos C.pos, ?_⟩
  intro x y hxy
  have step (x : M) (n : ℤ) : g ((g ^ n) x) = (g ^ (n+1)) x := by
    rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
  choose p hp _ using fun n => C.lift _ _ ((hxy n).trans_lt (half_lt_self C.pos))
  choose F hF he using fun n : ℤ => C.step ((g ^ n) x) ((g ^ (n+1)) x)
    (by rw [step, dist_self]; exact C.pos)
  have lifted (n : ℤ) : F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2) :=
    (he n _ _).mp (by rw [hp, hp, step])
  have zero (n : ℤ) : F n (C.o.1, C.o.2) = (C.o.1, C.o.2) :=
    (he n C.o C.o).mp (by rw [C.center, C.center, step])
  have h₀ : p 0 = C.o := dist_le_zero.mp
    (cross_bound F C.lt hF p (fun _ => C.o) lifted (a := 0)
      (fun n => by rw [zero, dist_self, mul_zero]) 0)
  have hy := hp 0
  rwa [h₀, C.center, zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply] at hy

/-- Local blocks provide both expansivity and two-sided shadowing
without a gap involving the chart norms or separate Lipschitz assumptions. -/
theorem BlockCharts.topologicalAnosov [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (B : BlockCharts g S U) : Dynamics.IsTopologicalAnosov g := by
  obtain ⟨R,_,C,_⟩ := B.boxes
  exact ⟨⟨_,C.expansive⟩, C.shadowing⟩

end OneSided
