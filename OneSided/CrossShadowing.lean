module

public import OneSided.CrossSequence
public import OneSided.CrossCharts
public import OneSided.FixedScale

/-!
# Quantitative shadowing from the one-step cross equations

A jump of size at most `d` makes the chart centers an approximate solution
with residual at most `2 B d`. Solving on the whole integer line costs a
factor `1 / (1-q)`. There is no prior shadowing or intersection assumption.
-/

@[expose] public section

open Function Metric
open scoped NNReal
namespace OneSided.CrossCharts

variable {M S U : Type} [MetricSpace M] [MetricSpace S] [MetricSpace U] {g : M ≃ₜ M}
  (C : CrossCharts g S U)

/-- Compare the center to a lift of the image in the next chart. -/
theorem residual {x y : M} (h : dist (g x) y < C.ρ)
    {F : S × U → S × U} (hF : LipschitzWith C.q F)
    (he : ∀ z w, g (C.φ x z) = C.φ y w ↔ F (z.1, w.2) = (w.1, z.2)) :
    dist (F C.o) C.o ≤ 2 * C.B * dist (g x) y := by
  obtain ⟨w,hw,hb⟩ := C.lift y (g x) ((dist_comm _ _).trans_lt h)
  rw [dist_comm y] at hb
  have e := (he C.o w).mp (by rw [C.center, hw])
  have a : dist C.o (C.o.1,w.2) ≤ dist C.o w := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le (by simp [dist_nonneg]) (le_max_right _ _)
  have b : dist (w.1,C.o.2) C.o ≤ dist C.o w := by
    rw [dist_comm, Prod.dist_eq, Prod.dist_eq]
    exact max_le (le_max_left _ _) (by simp [dist_nonneg])
  apply (dist_triangle _ (F (C.o.1,w.2)) _).trans
  have h₁ := (hF.dist_le_mul C.o (C.o.1,w.2)).trans
    ((mul_le_of_le_one_left dist_nonneg (NNReal.coe_lt_one.mpr C.lt).le).trans a)
  rw [e] at h₁ ⊢
  rw [mul_assoc, two_mul]
  exact add_le_add (h₁.trans hb) (b.trans hb)

private theorem orbit_eq (p : ℤ → M) (hp : ∀ n, g (p n) = p (n+1)) (n : ℤ) :
    (g ^ n) (p 0) = p n := by
  induction n with
  | zero => rw [zpow_zero, Homeomorph.one_apply]
  | succ k ih =>
    rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one, ih, hp, add_comm]
  | pred k ih =>
    apply g.injective
    rw [hp, sub_add_cancel, ← ih]
    conv_lhs => lhs; rw [← zpow_one g]
    rw [← Dynamics.homeomorph_zpow_add_apply, add_comm, sub_add_cancel]

variable [BoundedSpace S] [BoundedSpace U] [CompleteSpace S] [CompleteSpace U]

/-- Lipschitz shadowing for all two-sided pseudo-orbits at the chart scale. -/
theorem trace {d : ℝ} (hd : d ≤ C.ρ) (ξ : ℤ → M)
    (hξ : ∀ n, dist (g (ξ n)) (ξ (n+1)) < d) :
    ∃ z : M, ∀ n : ℤ, dist ((g ^ n) z) (ξ n) ≤
      C.A * (2 * C.B * d / (1 - (C.q : ℝ))) := by
  let : Nonempty S := ⟨C.o.1⟩
  let : Nonempty U := ⟨C.o.2⟩
  choose F hF he using fun n => C.step _ _ ((hξ n).trans_le hd)
  obtain ⟨p,hp⟩ := cross_full F C.lt hF
  let w (n : ℤ) := C.φ (ξ n) (p n)
  have hw (n : ℤ) : g (w n) = w (n+1) := (he n _ _).mpr (hp n)
  let a := 2 * C.B * d / (1 - (C.q : ℝ))
  have hr (n : ℤ) : dist (F n C.o) C.o ≤ (1 - (C.q : ℝ)) * a := by
    unfold a
    rw [mul_div_cancel₀ _ (sub_pos.mpr (NNReal.coe_lt_one.mpr C.lt)).ne']
    exact (C.residual ((hξ n).trans_le hd) (hF n) (he n)).trans
      (mul_le_mul_of_nonneg_left (hξ n).le (mul_nonneg (by norm_num) C.posB.le))
  refine ⟨w 0,fun n => ?_⟩
  rw [orbit_eq w hw]
  have b : dist (p n) C.o ≤ a := cross_bound F C.lt hF p (fun _ => C.o) hp hr n
  exact (C.center (ξ n) ▸ C.chart (ξ n) (p n) C.o : dist (w n) (ξ n) ≤ _).trans
    (mul_le_mul_of_nonneg_left b C.posA.le)

include C in
theorem shadowing : Dynamics.HasTwoSidedShadowing g := by
  intro ε hε
  have hq := sub_pos.mpr (NNReal.coe_lt_one.mpr C.lt)
  have hB : 0 < 2 * C.B := mul_pos (by norm_num) C.posB
  let r := ε / C.A * (1 - (C.q : ℝ)) / (2 * C.B)
  have hr : 0 < r := div_pos (mul_pos (div_pos hε C.posA) hq) hB
  refine ⟨min C.ρ (r/2), lt_min C.pos (half_pos hr), fun ξ hξ => ?_⟩
  obtain ⟨z,hz⟩ := C.trace (min_le_left _ _) ξ hξ.2
  refine ⟨z,hε,fun n => (hz n).trans_lt ?_⟩
  rw [mul_comm C.A, ← lt_div_iff₀ C.posA, div_lt_iff₀ hq,
    mul_comm (2 * C.B), ← lt_div_iff₀ hB]
  exact (min_le_right _ _).trans_lt (half_lt_self hr)

include C in
/-- The two core radii may be chosen independently. -/
theorem fixed (R : OrbitRates g) (V : OrbitRates g.symm) : FixedScale R V := by
  obtain ⟨ε,hε,h⟩ := bracket_of_shadowing C.shadowing (lt_min R.radius_pos V.radius_pos)
  refine ⟨ε,hε,fun x y hxy => ?_⟩
  obtain ⟨w,hs,hu⟩ := h x y hxy
  exact ⟨w,fun n => (hs n).trans (min_le_left _ _),
    fun n => (hu n).trans (min_le_right _ _)⟩

end OneSided.CrossCharts
