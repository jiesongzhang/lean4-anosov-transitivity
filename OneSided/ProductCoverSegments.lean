module

public import OneSided.Radial
public import OneSided.BallLifting

/-!
# Minimizing segments from paths with arbitrarily small additive error

The approximating maps need not even be continuous. Work in a compact
product of closed balls and close the set of possible errors. For a
compact Riemannian manifold, choose a point at each prescribed distance
from the starting point along a near-minimizing path. Additivity of
path length controls every chord, regardless of the order of the choices.
-/

@[expose] public section

open Function Filter Set Metric Topology Manifold Bundle
open scoped unitInterval ENNReal
namespace OneSided.ProductCover

theorem interval_dist (s t : I) : dist s t ≤ 1 := by
  rw [Subtype.dist_eq,Real.dist_eq,abs_le]
  constructor <;> linarith only [s.2.1,s.2.2,t.2.1,t.2.2]

theorem segments_of_slack {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (H : ∀ x y : Y, ∀ ε : ℝ, 0 < ε → ∃ γ : I → Y, γ 0 = x ∧ γ 1 = y ∧
      ∀ a b, dist (γ a) (γ b) ≤ dist x y * dist a b + ε) : HasSegments Y := by
  intro x y
  let R := dist x y + 1
  let B := closedBall x R
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := {p : ℝ × (I → B) | (p.2 0).val = x ∧ (p.2 1).val = y ∧
    ∀ a b : I, dist (p.2 a).val (p.2 b).val ≤ dist x y * dist a b + p.1}
  have ev (a : I) : Continuous (fun p : ℝ × (I → B) => (p.2 a).val) :=
    continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd)
  have hc : IsClosed S := by
    unfold S
    simp only [ofPred_and,ofPred_forall]
    exact (isClosed_eq (ev 0) continuous_const).inter
      ((isClosed_eq (ev 1) continuous_const).inter
        (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le
          ((ev a).dist (ev b)) (continuous_const.add continuous_fst)))
  have h₀ : (0 : ℝ) ∈ Prod.fst '' S := by
    apply (isClosedMap_fst_of_compactSpace _ hc).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min 1 (ε/2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos hε)
    obtain ⟨γ,hx,hy,hγ⟩ := H x y δ hδ
    have hb (s : I) : γ s ∈ B := by
      apply mem_closedBall.mpr
      have hh := hγ s 0
      rw [hx] at hh
      exact hh.trans (add_le_add (mul_le_of_le_one_right dist_nonneg (interval_dist _ _))
        (min_le_left _ _))
    let c (s : I) : B := ⟨γ s,hb s⟩
    refine ⟨δ,⟨(δ,c),⟨hx,hy,hγ⟩,rfl⟩,?_⟩
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  obtain ⟨⟨ε,γ⟩,⟨hx,hy,hγ⟩,he⟩ := h₀
  change ε = 0 at he
  subst ε
  let c (t) := (γ t).val
  have speed (s t) : dist (c s) (c t) ≤ dist x y * dist s t :=
    (hγ s t).trans_eq (add_zero _)
  have hl : LipschitzWith ⟨dist x y,dist_nonneg⟩ c := LipschitzWith.of_dist_le_mul speed
  refine ⟨c,hl.continuous,hx,hy,fun a b hab => (speed a b).trans_eq ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M]

theorem riemannian_segments (J : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsManifold J 1 M] [IsRiemannianManifold J M] [CompactSpace M] : HasSegments M := by
  apply segments_of_slack
  intro x y ε hε
  have hp : 0 < dist x y + ε := by positivity
  have he : riemannianEDist J x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff hp]
    exact lt_add_of_pos_right _ hε
  obtain ⟨γ,hx,hy,hγ,hg⟩ := exists_lt_of_riemannianEDist_lt he
  have eq (p q : M) : edist p q = riemannianEDist J p q := IsRiemannianManifold.out p q
  have hs (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      dist x (γ a) + dist (γ a) (γ b) + dist (γ b) y ≤ dist x y + ε := by
    rw [← ENNReal.ofReal_le_ofReal_iff hp.le,ENNReal.ofReal_add (by positivity) dist_nonneg,
      ENNReal.ofReal_add dist_nonneg dist_nonneg,← edist_dist,← edist_dist,← edist_dist,
      eq,eq,eq]
    apply le_trans _ hg.le
    have h₁ := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl (hab.trans hb)))
      hx (rfl : γ a = γ a) ha
    have h₂ := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ha hb))
      (rfl : γ a = γ a) (rfl : γ b = γ b) hab
    have h₃ := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc (ha.trans hab) le_rfl))
      (rfl : γ b = γ b) hy hb
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by
      rw [pathELength_add ha hab,pathELength_add (ha.trans hab) hb])
  have hit (t : I) : ∃ u ∈ Icc (0 : ℝ) 1, dist x (γ u) = dist x y * t ∧
      (t = 0 → γ u = x) ∧ (t = 1 → γ u = y) := by
    by_cases h₀ : t = 0
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [hx,h₀]⟩
    by_cases h₁ : t = 1
    · exact ⟨1,right_mem_Icc.mpr zero_le_one,by simp [hy,h₁]⟩
    have hc : ContinuousOn (fun u => dist x (γ u)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc zero_le_one hc
      (show dist x y * t.val ∈ Icc (dist x (γ 0)) (dist x (γ 1)) from by
        rw [hx,hy,dist_self]
        exact ⟨mul_nonneg dist_nonneg t.2.1,mul_le_of_le_one_right dist_nonneg t.2.2⟩)
    exact ⟨u,hu,hu',fun e => (h₀ e).elim,fun e => (h₁ e).elim⟩
  choose τ hτ hτ' using hit
  have step (s t : I) (ht : τ s ≤ τ t) :
      dist (γ (τ s)) (γ (τ t)) ≤ dist x y * dist s t + ε := by
    have hd := hs _ _ (hτ s).1 ht (hτ t).2
    have hu := dist_triangle x (γ (τ t)) y
    rw [(hτ' s).1] at hd
    rw [(hτ' t).1] at hu
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm]
    linarith only [hd,hu,mul_le_mul_of_nonneg_left (le_abs_self ((t : ℝ) - s)) (dist_nonneg
      (x := x) (y := y))]
  refine ⟨γ ∘ τ,(hτ' 0).2.1 rfl,(hτ' 1).2.2 rfl,?_⟩
  intro s t
  rcases le_total (τ s) (τ t) with h | h
  · exact step s t h
  rw [dist_comm,dist_comm s t]
  exact step t s h

end OneSided.ProductCover
