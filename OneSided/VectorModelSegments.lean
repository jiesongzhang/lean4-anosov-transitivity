module

public import OneSided.OrbitDistance
public import OneSided.Energy
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# From approximate arcs to properness and minimizing segments

A single compact ball at the identity suffices in a left-invariant
length metric. Bisecting an approximate shortest path grows the radius
geometrically. Pointwise compactness on a larger closed ball then gives
a minimizing path with the prescribed endpoints.
-/

@[expose] public section
noncomputable section

namespace OneSided.LogCoordinates
open Function Filter Metric Set Topology unitInterval
open scoped Pointwise

/-- Arbitrarily close upper bounds in the Lipschitz path definition
of intrinsic distance. -/
def AlmostLength (S : Type) [MetricSpace S] : Prop :=
  ∀ (x y : S) (r : ℝ), dist x y < r → Reach (Homeomorph.refl S) 1 r x y

namespace AlmostLength
variable {S : Type} [MetricSpace S] (h : AlmostLength S)
include h

theorem proper [Group S] [ContinuousMul S] [IsIsometricSMul S S]
    (small : ∃ r : ℝ, 0 < r ∧ IsCompact (closedBall (1 : S) r)) : ProperSpace S := by
  obtain ⟨r, hr, hcomp⟩ := small
  have grow (s : ℝ) (hs : 0 < s) (hc : IsCompact (closedBall (1 : S) s)) :
      IsCompact (closedBall (1 : S) (3/2*s)) := by
    apply (hc.mul hc).of_isClosed_subset isClosed_closedBall
    intro x hx
    have he : dist 1 x < 2*s := by
      rw [dist_comm]
      linarith only [mem_closedBall.mp hx, hs]
    obtain ⟨c, h0, h1, hl⟩ := h 1 x _ he
    let m : I := ⟨1/2, by constructor <;> norm_num⟩
    have hd0 : dist m 0 = 1/2 := by norm_num [m, Subtype.dist_eq, Real.dist_eq]
    have hd1 : dist 1 m = 1/2 := by norm_num [m, Subtype.dist_eq, Real.dist_eq]
    have hleft : dist (c m) 1 ≤ s := by
      have he := hl 0 m 0
      rw [h0, hd0] at he
      simpa only [iterate_zero_apply, pow_zero, one_mul, show 2*s*(1/2) = s by ring] using he
    have hright : dist x (c m) ≤ s := by
      have he := hl 0 1 m
      rw [h1, hd1] at he
      simpa only [iterate_zero_apply, pow_zero, one_mul, show 2*s*(1/2) = s by ring] using he
    refine Set.mem_mul.mpr ⟨c m, mem_closedBall.mpr hleft, (c m)⁻¹*x, ?_, mul_inv_cancel_left _ _⟩
    rw [mem_closedBall, ← dist_mul_left (c m), mul_inv_cancel_left, mul_one]
    exact hright
  have all (n : ℕ) : IsCompact (closedBall (1 : S) ((3/2)^n*r)) := by
    induction n with
    | zero => simpa using hcomp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact grow _ (by positivity) ih
  constructor
  intro x R
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R/r) (show (1 : ℝ) < 3/2 by norm_num)
  apply ((all n).image ((continuous_const (y := x)).mul continuous_id)).of_isClosed_subset
    isClosed_closedBall
  intro y hy
  refine ⟨x⁻¹*y, ?_, mul_inv_cancel_left _ _⟩
  rw [mem_closedBall, ← dist_mul_left x, mul_inv_cancel_left, mul_one]
  exact (mem_closedBall.mp hy).trans ((div_lt_iff₀ hr).mp hn).le

theorem segments [ProperSpace S] : HasSegments S := by
  intro x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  let K := closedBall x (d+1)
  let a : K := ⟨x, mem_closedBall_self (by positivity)⟩
  let b : K := ⟨y, mem_closedBall.mpr (by rw [dist_comm]; exact (lt_add_one _).le)⟩
  let U := {r : ℝ | Reach (Homeomorph.refl K) 1 r a b}
  have hu : IsClosed U := (reach_closed (Homeomorph.refl K) 1).preimage
    (continuous_id.prodMk (continuous_const (y := (a, b))))
  have near {r : ℝ} (hr : d < r) : r ∈ U := by
    let R := min r (d+1)
    obtain ⟨c, h0, h1, hc⟩ := h x y R (lt_min hr (lt_add_one _))
    have hm (s : I) : c s ∈ K := by
      have hl : dist s 0 ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa only [show ((0 : I) : ℝ) = 0 by rfl, sub_zero, abs_of_nonneg s.property.1] using s.property.2
      have he : dist (c s) x ≤ R * dist s 0 := by
        simpa only [iterate_zero_apply, h0, pow_zero, one_mul] using hc 0 s 0
      exact mem_closedBall.mpr (he.trans ((mul_le_of_le_one_right
        (le_min (hd.trans hr.le) (hd.trans (lt_add_one _).le)) hl).trans (min_le_right _ _)))
    refine ⟨fun s => ⟨c s, hm s⟩, Subtype.ext h0, Subtype.ext h1, ?_⟩
    intro n s t
    have he : dist (c s) (c t) ≤ R * dist s t := by simpa using hc 0 s t
    change dist (id^[n] (⟨c s, hm s⟩ : K)) (id^[n] (⟨c t, hm t⟩ : K)) ≤ _
    rw [iterate_id, one_pow, one_mul]
    exact he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
  have hreach : d ∈ U := by
    have ht : Tendsto id (𝓝[>] d) (𝓝 d) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact hu.mem_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hr => near hr)
  obtain ⟨c,h0,h1,hc⟩ := hreach
  let p (s : I) := (c s).val
  have he (s t : I) : dist (p s) (p t) ≤ d * dist s t := by
    change dist (c s) (c t) ≤ _
    simpa only [iterate_zero_apply, pow_zero, one_mul] using hc 0 s t
  have hl : LipschitzWith ⟨d, hd⟩ p := LipschitzWith.of_dist_le_mul he
  refine ⟨p, hl.continuous, congrArg Subtype.val h0, congrArg Subtype.val h1, ?_⟩
  intro s t hst
  have hh := he t s
  rw [dist_comm (p t), Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (show (s : ℝ) ≤ t from hst))] at hh
  exact hh

end AlmostLength
end OneSided.LogCoordinates
