module

public import OneSided.BlockDerivative

/-!
# Strict derivatives of centered coordinate iterates

Both center labels are held fixed for a true step. Thus continuity of
the derivative at zero follows directly from the block error, even if
the coordinates chosen at nearby centers depend discontinuously on them.
-/

@[expose] public section
open Function Filter Topology
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M} (B : BlockCharts g S U)

theorem strict_at_center (x : M) :
    HasStrictFDerivAt (B.ψ x (g x)) ((B.stable x).toContinuousLinearMap.prodMap
      (B.Q x (g x)).toContinuousLinearMap) 0 := by
  have ht : Tendsto (fun z : S × U => (x,g x,z)) (𝓝 0) (𝓝 (x,g x,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hd : ∀ᶠ z in 𝓝 (0 : S × U), HasFDerivAt (B.ψ x (g x)) (B.D x (g x) z) z :=
    ht.eventually (B.deriv x)
  have he := hd.self_of_nhds.unique (B.derivative_at_center x)
  have hc : ContinuousAt (B.D x (g x)) 0 := by
    rw [ContinuousAt,he,tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    have hb := (B.error x).comp ht
    simpa only [Function.comp_def,stable] using hb
  rw [← he]
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hd hc

theorem strict_travel_derivative (x : M) (n : ℕ) :
    ∃ L : S × U →L[ℝ] S × U, HasStrictFDerivAt (B.travelMap x n) L 0 ∧
      ∀ v, L (v,0) = (segment g B.stable n x v,0) := by
  induction n with
  | zero => exact ⟨_, hasStrictFDerivAt_id _, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨L,hd,hl⟩ := ih
    have he := B.strict_at_center (g^[n] x)
    rw [← B.travel_zero x n] at he
    refine ⟨_,he.comp _ hd,fun v => ?_⟩
    rw [ContinuousLinearMap.comp_apply, hl]
    exact Prod.ext rfl (map_zero (B.Q (g^[n] x) (g (g^[n] x))))

end OneSided.BlockCharts
