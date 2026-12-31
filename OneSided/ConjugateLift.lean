module

public import OneSided.BlockConjugate

/-!
# The horizontal lift after a change of frame

The two stable models can use unrelated choices of boxes and inverses.
A common endpoint in the original chart forces equality of horizontal
coordinates by the Hölder comparison at equal centers.
-/

@[expose] public section
open Filter Metric Set Topology
namespace OneSided.BlockCharts.HolderChords

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)

include G in
theorem conjugate_coord (O : M → E ≃ₗᵢ[ℝ] E) (P : B.StableModel)
    (Q : (B.conjugate O).StableModel) :
    ∃ r > (0 : ℝ), ∀ x z, dist x z < r → (Q.coord x z).1 = (O x).symm (P.coord x z).1 := by
  obtain ⟨d,hd,h⟩ := P.coord_small G.radius
  obtain ⟨s,hs,h'⟩ := Q.coord_small G.radius
  refine ⟨min d s,lt_min hd hs,fun x z hz => ?_⟩
  obtain ⟨he,_,hu⟩ := h x z (hz.trans_le (min_le_left _ _))
  obtain ⟨he',_,hu'⟩ := h' x z (hz.trans_le (min_le_right _ _))
  let w := turn V (O x) (Q.coord x z)
  change B.φ x w = z at he'
  rw [mem_closedBall,dist_zero_right] at hu hu'
  have hw : ‖w‖ ≤ G.r := ((turn V (O x)).norm_map _).trans_le hu'
  have ht := G.compare x x (P.coord x z) w hu hw ((dist_self _).trans_lt G.radius)
  rw [he,he',dist_self,dist_self,zero_add,Real.zero_rpow G.positive.ne',mul_zero,
    LinearIsometryEquiv.symm_apply_apply] at ht
  rw [← (O x).apply_symm_apply (P.coord x z).1] at ht
  exact (O x).injective (dist_le_zero.mp ht)

end OneSided.BlockCharts.HolderChords
