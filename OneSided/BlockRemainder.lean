module

public import OneSided.BlockChordBounds

/-!
# Horizontal Taylor errors from ambient one-step Hölder estimates

Only the horizontal row of the derivative on the exact orbit graph is
compared with its value at zero. The other Hölder estimate compares
horizontal coordinates in two nearby ambient charts using the chosen
isometric frames. Neither estimate requires constructing stable leaves.
-/

@[expose] public section
open Function Filter Metric Set Topology
open scoped NNReal
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- Quantitative assumptions on the ambient charts alone. Centers
of two coordinate lifts can vary independently of their endpoints. -/
structure HolderChords (B : BlockCharts f E V) (J : M → M → E ≃ₗᵢ[ℝ] E) where
  r : ℝ
  K : ℝ
  α : ℝ
  radius : 0 < r
  nonneg : 0 ≤ K
  positive : 0 < α
  derivative : ∀ x z, ‖z‖ ≤ r →
    ‖(ContinuousLinearMap.fst ℝ E V).comp (B.D x (f x) z) -
      (B.stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)‖ ≤ K * ‖z‖ ^ α
  compare : ∀ x y z w, ‖z‖ ≤ r → ‖w‖ ≤ r → dist x y < r →
    dist w.1 ((J x y).symm (J x x z.1)) ≤ K * (dist x y + dist (B.φ x z) (B.φ y w)) ^ α

namespace HolderChords

variable [CompactSpace M] (D : B.HolderChords J)

/-- The mean value estimate on the ball of radius equal to the length
of the input chord avoids paying a fixed error at every scale. -/
theorem taylor :
    ∃ r : ℝ, 0 < r ∧ r ≤ D.r ∧ ∀ x z, ‖z‖ ≤ r →
      dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ D.K * ‖z‖ ^ D.α * ‖z‖ := by
  obtain ⟨d,hd,hu⟩ := uniform_blocks (g := f)
    (P := fun x y z (_ : E × V) => HasFDerivAt (B.ψ x y) (B.D x y z) z)
    (fun x => (show Tendsto (fun t : M × M × (E × V) × (E × V) => (t.1,t.2.1,t.2.2.1))
      (𝓝 (x,f x,0,0)) (𝓝 (x,f x,0)) from
      (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).continuousAt
      ).eventually (B.deriv x))
  refine ⟨min d D.r,lt_min hd D.radius,min_le_right _ _,fun x z hz => ?_⟩
  let T := (B.stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)
  let φ (w : E × V) := (B.ψ x (f x) w).1 - T w
  let L : ℝ≥0 := ⟨D.K * ‖z‖ ^ D.α,mul_nonneg D.nonneg (Real.rpow_nonneg (norm_nonneg _) _)⟩
  have h (w) (hw : w ∈ closedBall (0 : E × V) ‖z‖) :=
    hu x (f x) ((dist_self _).trans_lt hd) w
      (closedBall_subset_closedBall (hz.trans (min_le_left _ _)) hw) 0 (mem_closedBall_self hd.le)
  have hl : LipschitzOnWith L φ (closedBall (0 : E × V) ‖z‖) := by
    apply (convex_closedBall (0 : E × V) ‖z‖).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun w hw => (h w hw).fst.hasFDerivWithinAt.sub T.hasFDerivWithinAt)
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    exact NNReal.coe_le_coe.mp ((D.derivative x w (hw.trans (hz.trans (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw D.positive.le) D.nonneg))
  have he : B.ψ x (f x) 0 = 0 := B.travel_zero x 1
  have e : φ 0 = 0 := by simp [φ,he]
  have hh := hl.dist_le_mul z (mem_closedBall.mpr (dist_zero_right z).le)
    0 (mem_closedBall_self (norm_nonneg _))
  rw [e,dist_zero_right,dist_zero_right] at hh
  rw [dist_eq_norm]
  exact hh

omit [CompactSpace M] in
theorem stable_le (B : BlockCharts f E V) (x : M) (u v : E) :
    dist (B.stable x u) (B.stable x v) ≤ dist u v := by
  have h : ‖(B.stable x).toContinuousLinearMap‖ ≤ B.a := (B.germ x).self_of_nhds.1
  have ha : (B.a : ℝ) ≤ 1 :=
    NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact ((B.stable x).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h.trans ha))

/-- Accumulate the horizontal one-step errors along an actual sequence
of lifted points. Only the ambient Lipschitz growth through this finite
block enters the coefficient. -/
theorem accumulated (P : B.StableModel) (hf : LocallyLipschitz f)
    {N : ℕ} (hN : 0 < N) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ x z, z ∈ orbitCore (power f N) δ x →
      (∀ i : ℕ, P.CoordinateBounds D.r (f^[i] x) (f^[i] z)) ∧
      dist (P.coord (f^[N] x) (f^[N] z)).1 (segment f B.stable N x (P.coord x z).1) ≤
        L * dist x z ^ D.α * dist x z := by
  obtain ⟨r,hr,hr',ht⟩ := D.taylor
  obtain ⟨δ,hδ,hu⟩ := P.coordinate_bounds hN hr
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hf.locallyLipschitzOn
  let u (i : ℕ) := B.B * (K : ℝ)^i
  have hp (i) : 0 ≤ u i := mul_nonneg B.posB.le (pow_nonneg K.coe_nonneg _)
  let a (i : ℕ) := D.K * u i ^ D.α * u i
  have ha (i) : 0 ≤ a i :=
    mul_nonneg (mul_nonneg D.nonneg (Real.rpow_nonneg (hp i) _)) (hp i)
  refine ⟨δ,∑ i ∈ Finset.range N, a i,hδ,
    Finset.sum_nonneg (fun i _ => ha i),fun x z hz => ?_⟩
  have hb := hu x z hz
  refine ⟨fun i => ⟨(hb i).lift,(hb i).small.trans hr',(hb i).upper,(hb i).lower,(hb i).step⟩,?_⟩
  have hstep (i : ℕ) :
      dist (P.coord (f^[i+1] x) (f^[i+1] z)).1
        (B.stable (f^[i] x) (P.coord (f^[i] x) (f^[i] z)).1) ≤
        a i * dist x z ^ D.α * dist x z := by
    let w := P.coord (f^[i] x) (f^[i] z)
    have hi : ‖w‖ ≤ u i * dist x z := by
      have h := ((lipschitzOnWith_univ.mp hK).iterate i).dist_le_mul x z
      rw [NNReal.coe_pow] at h
      unfold u
      rw [mul_assoc]
      exact (hb i).upper.trans (mul_le_mul_of_nonneg_left h B.posB.le)
    rw [iterate_succ_apply',iterate_succ_apply',← (hb i).step]
    apply (ht _ _ (hb i).small).trans
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hi D.positive.le) D.nonneg)
      hi (norm_nonneg _) (mul_nonneg D.nonneg (Real.rpow_nonneg (mul_nonneg (hp _) dist_nonneg) _))
      ).trans_eq ?_
    rw [Real.mul_rpow (hp _) dist_nonneg]
    unfold a
    ring
  suffices ∀ n : ℕ, dist (P.coord (f^[n] x) (f^[n] z)).1
      (segment f B.stable n x (P.coord x z).1) ≤
      (∑ i ∈ Finset.range n, a i) * dist x z ^ D.α * dist x z from this N
  intro n
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,ContinuousLinearEquiv.trans_apply,Finset.sum_range_succ,add_comm _ (a n),
      add_mul,add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add (hstep n)
      ((stable_le B _ _ _).trans ih))

end HolderChords
end OneSided.BlockCharts
