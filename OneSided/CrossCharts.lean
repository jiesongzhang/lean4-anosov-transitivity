module

public import OneSided.ConeRates
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# One-step transitions between moving product charts

In a chart at `x` write a point as `(s,u)`. For the chart at `y` near
`g x`, solve the one-step equation for `(s',u)` in terms of `(s,u')`.
Only this map must be contracting. No chart regularity in the center,
invariant graphs, orbit estimates or intersections are assumed.

When the contraction beats the two coordinate comparison constants, the
two adjacent transitions give a three-time metric estimate. This stronger
numerical condition is unnecessary for shadowing.
-/

@[expose] public section

open Metric Filter Topology
open scoped NNReal
namespace OneSided

variable {M S U : Type} [MetricSpace M] [MetricSpace S] [MetricSpace U] {g : M ≃ₜ M}

/-- A common model box with charts at every point. The inverse estimate
only compares a lift with the center. The transition may depend on both
centers and is only required when the one-step error is small. -/
structure CrossCharts (g : M ≃ₜ M) (S U : Type) [MetricSpace S] [MetricSpace U] where
  o : S × U
  φ : M → S × U → M
  center : ∀ x, φ x o = x
  A : ℝ
  B : ℝ
  posA : 0 < A
  posB : 0 < B
  ρ : ℝ
  pos : 0 < ρ
  chart : ∀ x z w, dist (φ x z) (φ x w) ≤ A * dist z w
  lift : ∀ x y, dist x y < ρ → ∃ z, φ x z = y ∧ dist o z ≤ B * dist x y
  q : ℝ≥0
  lt : q < 1
  step : ∀ x y, dist (g x) y < ρ → ∃ F : S × U → S × U, LipschitzWith q F ∧
    ∀ z w, g (φ x z) = φ y w ↔ F (z.1, w.2) = (w.1, z.2)

namespace CrossCharts

variable (C : CrossCharts g S U)

/-- Even if the inverse map has a different modulus of continuity,
the same box with the coordinates interchanged works in reverse time. -/
theorem reverse [CompactSpace M] :
    ∃ D : CrossCharts g.symm U S, D.A = C.A ∧ D.B = C.B ∧ D.q = C.q := by
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) C.ρ C.pos
  let D : CrossCharts g.symm U S := {
    o := C.o.swap
    φ := fun x z => C.φ x z.swap
    center := C.center
    A := C.A
    B := C.B
    posA := C.posA
    posB := C.posB
    ρ := min r C.ρ
    pos := lt_min hr C.pos
    chart := by
      intro x z w
      simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm] using
        C.chart x z.swap w.swap
    lift := by
      intro x y h
      obtain ⟨z,hz,hb⟩ := C.lift x y (lt_min_iff.mp h).2
      exact ⟨z.swap, hz, by simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm]
        using hb⟩
    q := C.q
    lt := C.lt
    step := by
      intro x y h
      have hd : dist (g y) x < C.ρ := by
        simpa only [g.apply_symm_apply] using hu (a := y) (b := g.symm x)
          ((dist_comm _ _).trans_lt (lt_min_iff.mp h).1)
      obtain ⟨F,hF,he⟩ := C.step y x hd
      refine ⟨fun z => (F z.swap).swap, LipschitzWith.of_dist_le_mul ?_, ?_⟩
      · intro z w
        simpa only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, max_comm] using
          hF.dist_le_mul z.swap w.swap
      intro z w
      rw [g.symm_apply_eq, eq_comm, he]
      exact ⟨fun e => congrArg Prod.swap e, fun e => congrArg Prod.swap e⟩ }
  exact ⟨D,rfl,rfl,rfl⟩

/-- A bound on the exchanged coordinates of two actual one-step orbits. -/
theorem pair {x y : M} (hxy : g x = y) {z w : S × U}
    (he : g (C.φ x z) = C.φ y w) :
    max (dist C.o.1 w.1) (dist C.o.2 z.2) ≤ C.q * max (dist C.o z) (dist C.o w) := by
  obtain ⟨F,hF,h⟩ := C.step x y (by rw [hxy, dist_self]; exact C.pos)
  have h₀ := (h C.o C.o).mp (by rw [C.center, C.center, hxy])
  have b := hF.dist_le_mul (C.o.1,C.o.2) (z.1,w.2)
  rw [h₀, (h z w).mp he] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (max_le_max (le_max_left _ _) (le_max_right _ _)) C.q.coe_nonneg)

/-- The maximum metric at the middle time is controlled by one output
of each of the two neighboring transitions. -/
theorem three_time (gap : C.A * (C.q : ℝ) * C.B < 1) {x y : M}
    (h₀ : dist x y < C.ρ) (hprev : dist (g.symm x) (g.symm y) < C.ρ)
    (hnext : dist (g x) (g y) < C.ρ) :
    dist x y ≤ C.A * (C.q : ℝ) * C.B *
      max (dist (g.symm x) (g.symm y)) (dist (g x) (g y)) := by
  obtain ⟨u,hu,bu⟩ := C.lift _ _ hprev
  obtain ⟨v,hv,bv⟩ := C.lift _ _ h₀
  obtain ⟨w,hw,bw⟩ := C.lift _ _ hnext
  have h₁ := (max_le_iff.mp (C.pair (g.apply_symm_apply x) (z := u) (w := v)
    (by rw [hu, hv, g.apply_symm_apply]))).1
  have h₂ := (max_le_iff.mp (C.pair (x := x) rfl (z := v) (w := w) (by rw [hv, hw]))).2
  let d := max (dist (g.symm x) (g.symm y)) (dist (g x) (g y))
  let D := max (dist x y) d
  have bu' : dist C.o u ≤ C.B * D := bu.trans (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans (le_max_right _ _)) C.posB.le)
  have bv' : dist C.o v ≤ C.B * D := bv.trans (mul_le_mul_of_nonneg_left
    (le_max_left _ _) C.posB.le)
  have bw' : dist C.o w ≤ C.B * D := bw.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _)) C.posB.le)
  have b : dist C.o v ≤ C.q * (C.B * D) := max_le
    (h₁.trans (mul_le_mul_of_nonneg_left (max_le bu' bv') C.q.coe_nonneg))
    (h₂.trans (mul_le_mul_of_nonneg_left (max_le bv' bw') C.q.coe_nonneg))
  have h := (C.chart x C.o v).trans (mul_le_mul_of_nonneg_left b C.posA.le)
  rw [C.center, hv, ← mul_assoc, ← mul_assoc] at h
  rcases le_total (dist x y) d with hd | hd
  · rwa [show D = d from max_eq_right hd] at h
  rw [show D = dist x y from max_eq_left hd] at h
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (mul_nonneg (mul_nonneg C.posA.le C.q.coe_nonneg) C.posB.le)
      (le_max_of_le_left dist_nonneg)
  exact ((mul_lt_of_lt_one_left hp gap).not_ge h).elim

/-- No orbit-rate hypothesis remains if the chart loss is smaller
than the one-step contraction gap. -/
theorem hyperbolic [CompactSpace M] (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
    (gap : C.A * (C.q : ℝ) * C.B < 1) : Nonempty (LocalHyperbolicity g) := by
  apply LocalHyperbolicity.of_local hf hi
  intro x
  let t := C.A * (C.q : ℝ) * C.B
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg C.posA.le C.q.coe_nonneg) C.posB.le
  obtain ⟨θ,htθ,hθ⟩ := exists_between gap
  refine ⟨θ, ht.trans_lt htθ, hθ, ?_⟩
  have small (k : M → M) (hk : Continuous k) :
      ∀ᶠ p : M × M in 𝓝 (x,x), dist (k p.1) (k p.2) < C.ρ :=
    ((hk.comp continuous_fst).dist (hk.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds (by simp [C.pos]))
  filter_upwards [small id continuous_id, small _ g.symm.continuous,
    small _ g.continuous] with p h₀ h₁ h₂
  exact (C.three_time gap h₀ h₁ h₂).trans (mul_le_mul_of_nonneg_right htθ.le
    (le_max_of_le_left dist_nonneg))

end CrossCharts
end OneSided
