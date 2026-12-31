module

public import OneSided.TransportVariation

/-!
# The strict transverse derivative

The two source points approach the chart center independently.
Comparing the transported moving chords first and recentering them
only at the end yields a strict derivative in the fixed endpoint charts.
No differentiability or Lipschitz estimate for the transverse map is
assumed.
-/

@[expose] public section
open Filter Function Set Topology
namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E} {H : C.StepCharts}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} {δ ε : ℝ}

private theorem absorb {u v d : ℝ} (hd : 0 ≤ d)
    (he : 0 < ε) (he' : ε ≤ 1/6) (hv : v ≤ 2*u + d)
    (h : d ≤ ε * (3*v + 22*u)) :
    d ≤ 56*ε*u := by
  linarith only [mul_le_mul_of_nonneg_left hv he.le,h,
    mul_le_mul_of_nonneg_right he' hd]

private theorem substitute {u v u' v' : E} (I J : E ≃ₗᵢ[ℝ] E) (T L : E ≃L[ℝ] E)
    (he : 0 < ε) (he' : ε ≤ 1/6)
    (hT : ‖T.toContinuousLinearMap‖ ≤ 2) (hL : ‖L.toContinuousLinearMap‖ ≤ 3)
    (h₁ : dist u' (I u) ≤ ε * ‖u‖) (h₂ : dist v' (J v) ≤ ε * ‖v‖)
    (h₃ : dist v' (L u') ≤ ε * (‖v'‖ + 9 * ‖u'‖))
    (h₄ : dist (L (I u)) (J (T u)) ≤ ε * ‖u‖) :
    dist v (T u) ≤ 56*ε*‖u‖ := by
  have hv : ‖v‖ ≤ 2 * ‖u‖ + dist v (T u) := by
    have hx : dist 0 (T u) ≤ 2 * ‖u‖ := by
      rw [dist_zero_left]
      exact (T.toContinuousLinearMap.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    simpa only [dist_zero_left] using
      (dist_triangle_right (0 : E) v (T u)).trans (add_le_add hx le_rfl)
  refine absorb dist_nonneg he he' hv ?_
  have hbound (a c : E) (I : E ≃ₗᵢ[ℝ] E) (h : dist c (I a) ≤ ε * ‖a‖) :
      ‖c‖ ≤ 2 * ‖a‖ := by
    have h' := dist_triangle_right (0 : E) c (I a)
    rw [dist_zero_left,dist_zero_left,I.norm_map] at h'
    linarith only [h',h,mul_le_of_le_one_left (norm_nonneg a) (show ε ≤ 1 by linarith only [he'])]
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left (add_le_add (hbound v v' J h₂)
    (mul_le_mul_of_nonneg_left (hbound u u' I h₁) (show (0 : ℝ) ≤ 9 by norm_num))) he.le)
  have h₆ : dist (L u') (L (I u)) ≤ 3 * (ε * ‖u‖) := by
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at h₁
    exact (L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul hL h₁ (norm_nonneg _) (by norm_num))
  rw [← J.isometry.dist_eq v (T u)]
  rw [dist_comm] at h₂
  exact ((dist_triangle _ v' _).trans (add_le_add h₂
    ((dist_triangle _ (L u') _).trans (add_le_add h₅
      ((dist_triangle _ (L (I u)) _).trans (add_le_add h₆ h₄)))))).trans_eq (by ring)

theorem UniformTail.limit_bound (ht : H.UniformTail N U δ)
    {x y : M} {T : E ≃L[ℝ] E} (hxy : Reach (power f N).symm U.θ δ x y)
    (hT : Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap)) : ‖T.toContinuousLinearMap‖ ≤ 2 := by
  obtain ⟨_,_,_,h⟩ := ht
  obtain ⟨V,hV,_,hb⟩ := h x y hxy
  rwa [tendsto_nhds_unique hT hV]

private theorem fixed_apply {x y p q : M} {T L : E ≃L[ℝ] E}
    (h : dist (H.fixed x y p q L).toContinuousLinearMap T.toContinuousLinearMap ≤ ε)
    (u : E) : dist (L (H.identify x p u)) (H.identify y q (T u)) ≤ ε * ‖u‖ := by
  rw [← (H.identify y q).symm.isometry.dist_eq,LinearIsometryEquiv.symm_apply_apply,
    dist_eq_norm]
  rw [dist_eq_norm] at h
  exact (((H.fixed x y p q L).toContinuousLinearMap - T.toContinuousLinearMap).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

namespace Chords
variable [CompactSpace M] [FiniteDimensional ℝ E] [Nontrivial E] (V : H.Chords A)

/-- A pairwise derivative estimate along arbitrary convergent pairs of
chords. The only assumptions on the two legs are their unstable length
and that coincident source endpoints have coincident targets. -/
theorem strict (hr : V.Recenter) (h11 : C.Equation11) (hc : H.DiagonalControl)
    (ht : H.UniformTail N U δ) (hδ : 0 < δ) {x y : M} {T : E ≃L[ℝ] E}
    (hxy : Reach (power f N).symm U.θ δ x y)
    (hT : Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap))
    {ι : Type*} {l : Filter ι} {p q z w : ι → M}
    (hp : Tendsto p l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hq : Tendsto q l (𝓝 y)) (hw : Tendsto w l (𝓝 y))
    (hs : ∀ᶠ i in l,
      z i ∈ orbitCore (power f N) V.ρ (p i) ∧ w i ∈ orbitCore (power f N) V.ρ (q i) ∧
      Reach (power f N).symm U.θ δ (p i) (q i) ∧ Reach (power f N).symm U.θ δ (z i) (w i) ∧
      (p i = z i → q i = w i)) (he : 0 < ε) :
    ∀ᶠ i in l, ‖V.v y (w i) - V.v y (q i) - T (V.v x (z i) - V.v x (p i))‖ ≤
      ε * ‖V.v x (z i) - V.v x (p i)‖ := by
  let η := min (ε/56) (1/6)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/6 := min_le_right _ _
  obtain ⟨k,hk⟩ := ht.near_of_diagonal h11 hc hxy hT hη
  obtain ⟨d,hd,hd'⟩ := V.approximation h11 ht hδ hη (hη'.trans (by norm_num)) k
  have hx := hp.dist hz
  have hy := hq.dist hw
  rw [dist_self] at hx hy
  filter_upwards [hs,(hp.prodMk_nhds hq).eventually hk,
    (hp.prodMk_nhds hz).eventually (hr x η hη),
    (hq.prodMk_nhds hw).eventually (hr y η hη),
    hx.eventually_lt_const hd,hy.eventually_lt_const hd] with i hi h₁ h₂ h₃ h₄ h₅
  obtain ⟨hᵤ,hᵥ,h₆,h₇,h₈⟩ := hi
  by_cases heq : p i = z i
  · simp [heq,h₈ heq]
  obtain ⟨n,hn,hu⟩ := hd' _ _ _ _ hᵤ hᵥ h₆ h₇ h₄.le h₅.le heq
  rw [← dist_eq_norm]
  apply (substitute (H.identify x (p i)) (H.identify y (q i)) T _ hη hη'
    (ht.limit_bound hxy hT) (ht.norm_le h₆ n) (h₂ hᵤ) (h₃ hᵥ) hu
    (fixed_apply (h₁ h₆ n hn) _)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0 : ℝ) < 56)]
  exact min_le_left _ _

end Chords
end OneSided.Cocycle.StepCharts
