module

public import OneSided.HausdorffDisks
public import OneSided.BlockLeafChart

/-!
# Automatic Hausdorff disk estimates from block charts

The graph is Lipschitz on a bounded parameter disk. The inverse is
Lipschitz on countably many pieces by sorting the pointwise secant
constants. Hence small stable balls have finite mass and every stable
ball has positive mass in the horizontal dimension.
-/

@[expose] public section

open Set MeasureTheory Metric Function
open scoped ENNReal NNReal
namespace OneSided.BlockCharts

private theorem null_of_image_null {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [Nonempty X]
    {f : X → Y} {s : Set X} {d : ℕ}
    (h : ∀ x ∈ s, ∃ L > (0 : ℝ), ∀ y ∈ s, dist x y ≤ L * dist (f x) (f y))
    (hz : Measure.hausdorffMeasure d (f '' s) = 0) :
    Measure.hausdorffMeasure d s = 0 := by
  let V (n : ℕ) := {x ∈ s | ∀ y ∈ s, dist x y ≤ n * dist (f x) (f y)}
  have hs : s ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨L,_,hL⟩ := h x hx
    obtain ⟨n,hn⟩ := exists_nat_gt L
    exact mem_iUnion.mpr ⟨n,hx,fun y hy =>
      (hL y hy).trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)⟩
  have hi : InjOn f s := by
    intro x hx y hy he
    obtain ⟨L,_,hL⟩ := h x hx
    have hd := hL y hy
    rw [he,dist_self,mul_zero] at hd
    exact dist_le_zero.mp hd
  apply measure_mono_null hs
  apply measure_iUnion_null
  intro n
  let F := invFunOn f s
  have hl : LipschitzOnWith (n : ℝ≥0) F (f '' V n) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold F
    rw [hi.leftInvOn_invFunOn hx.1,hi.leftInvOn_invFunOn hy.1,NNReal.coe_natCast]
    exact hx.2 y hy.1
  have hb := hl.hausdorffMeasure_image_le (Nat.cast_nonneg d)
  have he : F '' (f '' V n) = V n := by
    rw [image_image,image_congr (show ∀ x ∈ V n, F (f x) = id x from
      fun _ hx => hi.leftInvOn_invFunOn hx.1),image_id]
  rwa [he,measure_mono_null (image_mono (show V n ⊆ s from fun _ hx => hx.1)) hz,
    mul_zero,nonpos_iff_eq_zero] at hb

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (B : BlockCharts g S U)

open OrbitLeaf

include B

theorem hausdorffDisks_of_bound {H : ℝ} (hH : 1 ≤ H)
    (hinv : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q)
    {N : ℕ} (hN : 0 < N) (A : PathAtlas (power g N)) :
    A.HausdorffDisks (Module.finrank ℝ S) := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : ProperSpace S := FiniteDimensional.proper ℝ S
  let d := Module.finrank ℝ S
  constructor
  · intro x
    obtain ⟨f,r,t,K,-,ht,-,hsub,hl,-⟩ := B.leaf_chart hH hinv hN A x
    refine ⟨t,ht,?_⟩
    have hb := hl.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    rw [ENNReal.rpow_natCast] at hb
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_ball_lt_top.ne)
      ((measure_mono hsub).trans hb)
  · intro x R hR hz
    obtain ⟨f,r,_,K,hr,-,h₀,-,hl,h⟩ := B.leaf_chart hH hinv hN A x
    have hc := hl.continuousOn.continuousAt (ball_mem_nhds (0 : S) hr)
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hc R hR
    have hsub : f '' ball 0 (min δ r) ⊆ ball (OrbitLeaf.center A x) R := by
      rintro _ ⟨u,hu,rfl⟩
      rw [← h₀]
      exact hnear (lt_min_iff.mp (mem_ball.mp hu)).1
    have hm := measure_ball_pos (Measure.hausdorffMeasure d) (0 : S) (lt_min hδ hr)
    apply hm.ne'
    apply null_of_image_null _ (measure_mono_null hsub hz)
    intro u hu
    obtain ⟨L,hL,h'⟩ := h u (ball_subset_ball (min_le_right _ _) hu)
    exact ⟨L,hL,fun _ hv => h' _ (ball_subset_ball (min_le_right _ _) hv)⟩

/-- A positive power can use the original chart system. -/
theorem hausdorffDisks (hi : LocallyLipschitz g.symm) {N : ℕ} (hN : 0 < N)
    (A : PathAtlas (power g N)) : A.HausdorffDisks (Module.finrank ℝ S) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hi.locallyLipschitzOn
  exact B.hausdorffDisks_of_bound (le_max_left 1 (K : ℝ))
    (fun x y => ((lipschitzOnWith_univ.mp hK).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) hN A

/-- For the original dynamics the atlas already gives the inverse bound. -/
theorem hausdorffDisks_one (A : PathAtlas g) :
    A.HausdorffDisks (Module.finrank ℝ S) :=
  B.hausdorffDisks_of_bound A.H_ge A.inverse (show 0 < 1 from Nat.zero_lt_one) A

end OneSided.BlockCharts
