module

public import OneSided.Energy
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Stable segments and distance to the complement of a basin

We reparametrize a minimizing segment by intrinsic arclength, stopping at the
center. The margin for a small subdisk and both comparisons with the distance
to the complement then follow from the triangle inequality. Successive
inverse iterates may take values in different intrinsic metric spaces.
-/

@[expose] public section

namespace OneSided

open Set Metric Function
open scoped unitInterval

variable {S T : Type*} [MetricSpace S] [MetricSpace T] {o z : S} {γ : ℝ → S}

/-- A path starting at z and ending at o at the first possible time. -/
structure Radial (o z : S) (γ : ℝ → S) : Prop where
  start : γ 0 = z
  stop : ∀ {t : ℝ}, dist z o ≤ t → γ t = o
  lip : LipschitzWith 1 γ

/-- Convert the unit interval segment of the leaf geometry to a stopped
segment on the real line. The degenerate segment requires no division. -/
theorem HasSegments.radial (h : HasSegments S) (o z : S) :
    ∃ γ : ℝ → S, Radial o z γ := by
  by_cases heq : z = o
  · subst z
    exact ⟨fun _ => o, rfl, fun _ => rfl,
      LipschitzWith.mk_one (fun _ _ => by simp)⟩
  have hlen := dist_pos.mpr heq
  obtain ⟨η, _, hz, ho, hη⟩ := h z o
  have hunit (a b : I) : dist (η a) (η b) ≤ dist z o * dist a b := by
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show a.val ≤ b.val from hab))]
      exact hη a b hab
    · rw [dist_comm (η a), abs_of_nonneg (sub_nonneg.mpr (show b.val ≤ a.val from hba))]
      exact hη b a hba
  let param (s : ℝ) : I := projIcc 0 1 zero_le_one (s / dist z o)
  refine ⟨fun s => η (param s), ?_, ?_, LipschitzWith.mk_one ?_⟩
  · have hzero : param 0 = 0 := by
      unfold param
      rw [zero_div, projIcc_left]
      rfl
    exact (congrArg η hzero).trans hz
  · intro t ht
    have hone : param t = 1 := by
      unfold param
      rw [projIcc_of_right_le _ ((one_le_div hlen).mpr ht)]
      rfl
    exact (congrArg η hone).trans ho
  · intro s t
    have hclip : dist (param s) (param t) ≤ dist (s / dist z o) (t / dist z o) := by
      simpa only [NNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one)).dist_le_mul
          (s / dist z o) (t / dist z o)
    apply (hunit (param s) (param t)).trans
    apply (mul_le_mul_of_nonneg_left hclip hlen.le).trans
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hlen, mul_div_cancel₀ _ hlen.ne',
      Real.dist_eq]

namespace Radial

variable (hγ : Radial o z γ)

include hγ

theorem step {t s : ℝ} (hts : t ≤ s) : dist (γ s) (γ t) ≤ s - t := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    using hγ.lip.dist_le_mul s t

/-- The remaining distance is exact, including times after arrival. -/
theorem radius (s : ℝ) (hs : 0 ≤ s) :
    dist (γ s) o = max (dist z o - s) 0 := by
  rcases le_total (dist z o) s with h | h
  · rw [hγ.stop h, dist_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have h₁ := hγ.step hs
    have h₂ := hγ.step h
    rw [hγ.start, sub_zero, dist_comm] at h₁
    rw [hγ.stop le_rfl, dist_comm] at h₂
    exact le_antisymm h₂ (by linarith only [dist_triangle z (γ s) o, h₁])

theorem mem {r t : ℝ} (hz : z ∈ closedBall o r) (ht : 0 ≤ t) :
    γ t ∈ closedBall o r := by
  rw [mem_closedBall, hγ.radius t ht]
  exact max_le ((sub_le_self _ ht).trans (mem_closedBall.mp hz))
    (dist_nonneg.trans (mem_closedBall.mp hz))

/-- For positive remaining length t the source ball has a margin of at
least t. The estimates are uniform as r approaches the first radius R. -/
theorem gap {A : Set S} {r R ρ t : ℝ} (hA : A.Nonempty) (hR : infDist o A = R)
    (hr : r < R) (hρ : R ≤ ρ / 2) (hz : z ∈ closedBall o r)
    (ht : 0 < t) (htz : t ≤ dist z o) :
    t ≤ infDist (γ t) A ∧ infDist (γ t) A ≤ ρ ∧
      closedBall (γ t) (t / 4) ⊆ closedBall o r := by
  have hd := mem_closedBall.mp hz
  have he := hγ.radius t ht.le
  rw [max_eq_left (sub_nonneg.mpr htz)] at he
  refine ⟨(le_infDist hA).mpr ?_, ?_, ?_⟩
  · intro w hw
    have hw' : infDist o A ≤ dist o w := infDist_le_dist_of_mem hw
    have htri := dist_triangle o (γ t) w
    rw [dist_comm o (γ t)] at htri
    linarith only [hd, he, hw', htri, hR, hr]
  · have htri : infDist (γ t) A ≤ infDist o A + dist (γ t) o :=
      infDist_le_infDist_add_dist
    linarith only [htri, he, hd, hr, hρ, hR, ht]
  · intro w hw
    exact mem_closedBall.mpr (by
      linarith only [dist_triangle w (γ t) o, mem_closedBall.mp hw, he, hd, ht])

end Radial

/-- Positive-radius balls in a space with minimizing segments have
the expected closure in the intrinsic metric. -/
theorem HasSegments.closure_ball (h : HasSegments S) (o : S) {r : ℝ} (hr : 0 < r) :
    closure (ball o r) = closedBall o r := by
  refine Subset.antisymm closure_ball_subset_closedBall ?_
  intro z hz
  obtain ⟨γ, hγ⟩ := h.radial o z
  refine Metric.mem_closure_iff.mpr fun ε hε => ⟨γ (ε / 2), ?_, ?_⟩
  · rw [mem_ball, hγ.radius _ (half_pos hε).le]
    exact max_lt (lt_of_lt_of_le (sub_lt_self _ (half_pos hε)) (mem_closedBall.mp hz)) hr
  · have hnear := hγ.step (half_pos hε).le
    rw [hγ.start, sub_zero, dist_comm] at hnear
    exact hnear.trans_lt (half_lt_self hε)

/-- In particular the radial approximation used by the boundary argument
needs no independent regularity of the leaf inclusion. -/
theorem HasSegments.radial_closure (h : HasSegments S) (o z : S) (hz : 0 < dist z o) :
    z ∈ closure (ball o (dist z o)) := by
  rw [h.closure_ball o hz]
  exact mem_closedBall.mpr le_rfl

/-- A point of first contact identifies the infimum without an additional
compactness or smoothness assumption. -/
theorem first_distance {A : Set S} {R : ℝ} (touch : ∃ z ∈ A, dist z o = R)
    (inside : ∀ z ∈ ball o R, z ∉ A) : infDist o A = R := by
  obtain ⟨z, hz, hdist⟩ := touch
  apply le_antisymm
  · exact (infDist_le_dist_of_mem hz).trans (by rw [dist_comm, hdist])
  · apply (le_infDist ⟨z, hz⟩).mpr
    intro x hx
    by_contra! h
    exact inside x (mem_ball.mpr (by rwa [dist_comm])) hx

/-- Change of leaf under a map preserving the complementary sets. -/
theorem gap_map {A : Set S} {B : Set T} {H : ℝ} {f : S → T}
    (hA : A.Nonempty) (hf : MapsTo f A B) (hH : 0 ≤ H)
    (hl : ∀ x y, dist (f x) (f y) ≤ H * dist x y) (x : S) :
    infDist (f x) B ≤ H * infDist x A := by
  rcases hH.eq_or_lt with hzero | hpos
  · obtain ⟨y, hy⟩ := hA
    apply (infDist_le_dist_of_mem (hf hy)).trans
    exact (hl x y).trans (by rw [← hzero, zero_mul, zero_mul])
  · rw [mul_comm, ← div_le_iff₀ hpos, le_infDist hA]
    intro y hy
    rw [div_le_iff₀ hpos, mul_comm]
    exact (infDist_le_dist_of_mem (hf hy)).trans (hl x y)

/-- Two-sided comparison between different leaves. Here f models one
backward step and θ bounds its inverse on the stable leaf. -/
theorem gap_bilipschitz {A : Set S} {B : Set T} {H θ : ℝ} (f : S ≃ₜ T)
    (hA : A.Nonempty) (hf : MapsTo f A B) (hi : MapsTo f.symm B A)
    (hH : 0 ≤ H) (hθ : 0 < θ)
    (hl : ∀ x y, dist (f x) (f y) ≤ H * dist x y)
    (hr : ∀ x y, dist (f.symm x) (f.symm y) ≤ θ * dist x y) (x : S) :
    infDist x A / θ ≤ infDist (f x) B ∧ infDist (f x) B ≤ H * infDist x A := by
  refine ⟨?_, gap_map hA hf hH hl x⟩
  obtain ⟨y, hy⟩ := hA
  have low := gap_map (show B.Nonempty from ⟨f y, hf hy⟩) hi hθ.le hr (f x)
  rwa [f.symm_apply_apply, mul_comm, ← div_le_iff₀ hθ] at low

end OneSided
