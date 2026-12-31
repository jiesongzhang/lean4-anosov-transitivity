module

public import OneSided.BlockCharts
public import OneSided.LeafDynamics

/-!
# Inverse coordinate estimates from the preceding transition

A chart has a Lipschitz lift only from its center. To compare it at a
second point, take a chart centered at the predecessor of that point.
The derivative bound for this one transition controls the distance
between the two original coordinates. Its norm need not be uniform in
the choice of point.
-/

@[expose] public section

open Set Metric Function
open scoped NNReal
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
  (B : BlockCharts g S U)

private theorem transition_lipschitz :
    ∃ R > (0 : ℝ), ∀ x y, dist (g x) y < R →
      ∃ K > (0 : ℝ), ∀ z ∈ closedBall (0 : S × U) R, ∀ w ∈ closedBall (0 : S × U) R,
        dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w ∧
        (g (B.φ x z) = B.φ y w ↔ B.ψ x y z = w) ∧
        dist (B.ψ x y z) (B.ψ x y w) ≤ K * dist z w := by
  let T (x y : M) := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  let H (x y : M) (z w : S × U) := dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w ∧
    (g (B.φ x z) = B.φ y w ↔ B.ψ x y z = w)
  obtain ⟨R,hR,h⟩ := uniform_derivative_blocks (g := g) (T := T) (P := H)
    B.tolerance B.deriv B.error (fun x => (B.germ x).mono fun _ ht => ht.2.2)
  refine ⟨R,hR,fun x y hxy => ?_⟩
  obtain ⟨hd,he,hg⟩ := h x y hxy
  have hb (z) (hz : z ∈ closedBall 0 R) : ‖B.D x y z‖ ≤ B.b + ‖T x y‖ :=
    (norm_le_insert' _ _).trans ((add_comm _ _).trans_le (add_le_add_left (he z hz) _))
  refine ⟨_,add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr B.tolerance) (norm_nonneg (T x y)),
    fun z hz w hw => ⟨(hg z hz w hw).1,(hg z hz w hw).2,?_⟩⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hw hz

/-- One radius works throughout the base. The inverse Lipschitz constant
is allowed to depend on the first point in this radius. -/
theorem inverse_secants {H : ℝ} (hHge : 1 ≤ H)
    (hi : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q) :
    ∃ r > (0 : ℝ), ∀ x z, z ∈ ball (0 : S × U) r → ∃ K > (0 : ℝ),
      ∀ w ∈ ball (0 : S × U) r, dist z w ≤ K * dist (B.φ x z) (B.φ x w) := by
  obtain ⟨R,hR,h⟩ := B.transition_lipschitz
  let c := min R (min B.ρ (R/B.B))
  have hc : 0 < c := lt_min hR (lt_min B.pos (div_pos hR B.posB))
  have hH := zero_lt_one.trans_le hHge
  have hL : 0 < 2*H*B.A := mul_pos (mul_pos zero_lt_two hH) B.posA
  let r := min R (c / (2*H*B.A))
  have hr : 0 < r := lt_min hR (div_pos hc hL)
  have h0 := mem_closedBall_self (x := (0 : S × U)) hR.le
  have small : ball (0 : S × U) r ⊆ closedBall 0 R :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  refine ⟨r,hr,fun x z hz => ?_⟩
  obtain ⟨_,_,hc'⟩ := h x (g x) ((dist_self _).trans_lt hR)
  have close (w) (hw : w ∈ ball (0 : S × U) r) :
      H * dist (B.φ x w) x < c/2 := by
    have h' := (hc' w (small hw) 0 h0).1
    rw [B.center] at h'
    have hw' := (lt_div_iff₀ hL).mp (lt_min_iff.mp (mem_ball.mp hw)).2
    linarith only [mul_le_mul_of_nonneg_left h' hH.le,hw']
  let a := g.symm (B.φ x z)
  have ha : dist (g a) x < R := by
    rw [show g a = B.φ x z from g.apply_symm_apply _]
    exact (le_mul_of_one_le_left dist_nonneg hHge).trans_lt
      ((close z hz).trans ((half_lt_self hc).trans_le (min_le_left _ _)))
  obtain ⟨K,hK,hk⟩ := h a x ha
  have h₀ : B.ψ a x 0 = z := (hk 0 h0 z (small hz)).2.1.mp
    (by rw [B.center]; exact g.apply_symm_apply _)
  refine ⟨K * (B.B * H),mul_pos hK (mul_pos B.posB hH),fun w hw => ?_⟩
  let b := g.symm (B.φ x w)
  have hab : dist a b ≤ H * dist (B.φ x z) (B.φ x w) := hi _ _
  have ht : dist a b < c := by
    have h' := mul_le_mul_of_nonneg_left (dist_triangle_right (B.φ x z) (B.φ x w) x) hH.le
    linarith only [hab,h',close z hz,close w hw]
  have h' := (lt_min_iff.mp (lt_min_iff.mp ht).2)
  obtain ⟨v,hv,hvb⟩ := B.lift a b h'.1
  have hmem : v ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    exact hvb.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp h'.2).le)
  have hw' : B.ψ a x v = w := (hk v hmem w (small hw)).2.1.mp
    (by rw [hv]; exact g.apply_symm_apply _)
  have hb := (hk 0 h0 v hmem).2.2
  rw [h₀,hw',dist_zero_left] at hb
  rw [mul_assoc,mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (hvb.trans (mul_le_mul_of_nonneg_left hab B.posB.le)) hK.le)

end OneSided.BlockCharts
