module

public import OneSided.BlockCharts
public import OneSided.LocalFrames

/-!
# Ambient Lipschitz bounds from block charts

Uniform continuity keeps the exact transition bounded on a fixed
coordinate ball. The mean value estimate for its nonlinear remainder
then bounds the entire linear block, including the expanding direction.
In reverse time a uniform bound for the inverse stable step and the
given inverse vertical estimate absorb the remainder.
-/

@[expose] public section

open Metric Set Topology Function Filter
open scoped NNReal

namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M ≃ₜ M} (B : BlockCharts f E V)

/-- The full linearization at the exact step. -/
noncomputable def linearStep (x : M) : E × V →L[ℝ] E × V :=
  (B.stable x).toContinuousLinearMap.prodMap (B.Q x (f x)).toContinuousLinearMap

/-- A uniform radius for comparison at the exact step. -/
theorem ambient_control {ε : ℝ≥0} (he : 0 < ε) :
    ∃ R > (0 : ℝ),
      (∀ x z, ‖z‖ ≤ R → dist x (B.φ x z) ≤ B.A * ‖z‖) ∧
      (∀ x z, ‖z‖ ≤ R → ∀ w, ‖w‖ ≤ R →
        (f (B.φ x z) = B.φ (f x) w ↔ B.ψ x (f x) z = w)) ∧
      (∀ x z, ‖z‖ ≤ R → ‖B.ψ x (f x) z - B.linearStep x z‖ ≤ ε * ‖z‖) := by
  let T (x y : M) := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  let H (x y : M) (z w : E × V) :=
    dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w ∧
    (f (B.φ x z) = B.φ y w ↔ B.ψ x y z = w)
  obtain ⟨R,hR,h⟩ := uniform_derivative_blocks (g := f) (T := T) (P := H) he
    B.deriv B.error (fun x => (B.germ x).mono fun _ hi => hi.2.2)
  have hc (x : M) := h x (f x) ((dist_self _).trans_lt hR)
  have hin {z : E × V} (hz : ‖z‖ ≤ R) : z ∈ closedBall (0 : E × V) R :=
    mem_closedBall.mpr ((dist_zero_right z).trans_le hz)
  have h₀ : (0 : E × V) ∈ closedBall 0 R := mem_closedBall_self hR.le
  refine ⟨R,hR,?_,fun x z hz w hw => ((hc x).2.2 z (hin hz) w (hin hw)).2,?_⟩
  · intro x z hz
    have h₁ := ((hc x).2.2 z (hin hz) 0 h₀).1
    rwa [B.center, dist_zero_right, dist_comm] at h₁
  intro x z hz
  let ψ (u : E × V) := B.ψ x (f x) u - B.linearStep x u
  have hl : LipschitzOnWith ε ψ (closedBall 0 R) := by
    apply (convex_closedBall (0 : E × V) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun w hw => ((hc x).1 w hw).sub (B.linearStep x).hasFDerivWithinAt)
    exact fun w hw => NNReal.coe_le_coe.mp ((hc x).2.1 w hw)
  have hψ : ψ 0 = 0 := by
    have h₁ := ((hc x).2.2 0 h₀ 0 h₀).2.mp (by rw [B.center,B.center])
    simp only [ψ,h₁,map_zero,sub_zero]
  have h₂ := hl.dist_le_mul _ (hin hz) _ h₀
  rwa [hψ,dist_zero_right,dist_zero_right] at h₂

omit [CompactSpace M] in
/-- Nearby points admit lifts of arbitrarily small prescribed size. -/
theorem small_lifts {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0 : ℝ), ∀ x y, dist x y < δ → ∃ z,
      B.φ x z = y ∧ ‖z‖ ≤ B.B * dist x y ∧ ‖z‖ ≤ R := by
  refine ⟨min B.ρ (R/B.B),lt_min B.pos (div_pos hR B.posB),?_⟩
  intro x y hxy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hxy
  obtain ⟨z,he,hz⟩ := B.lift x y h₁
  exact ⟨z,he,hz,hz.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp h₂).le)⟩

omit [CompactSpace M] in
theorem linear_bound_on_ball {r R : ℝ} (hr : 0 < r) (T : E × V →L[ℝ] E × V)
    (hb : ∀ z, ‖z‖ ≤ r → ‖T z‖ ≤ R) (z : E × V) :
    ‖T z‖ ≤ R / r * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have he : ‖(r / ‖z‖) • z‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  have hh := hb _ he.le
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ hp] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
  exact hh

/-- The expanding block has a uniform bound even though the chart
hypotheses only bound its inverse. Use the exact lifting relation to
bound the nonlinear map on one small ball and then rescale. -/
theorem linear_upper :
    ∃ L > (0 : ℝ), ∀ x z, ‖B.linearStep x z‖ ≤ L * ‖z‖ := by
  obtain ⟨R,hR,hc,he,ht⟩ := B.ambient_control (ε := 1) zero_lt_one
  obtain ⟨δ,hδ,hl⟩ := B.small_lifts hR
  obtain ⟨u,hu,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
  let r := min R (u / B.A / 2)
  have hr : 0 < r := lt_min hR (half_pos (div_pos hu B.posA))
  have hr' : r ≤ R := min_le_left _ _
  refine ⟨(R+r)/r,by positivity,fun x => linear_bound_on_ball hr (B.linearStep x) ?_⟩
  intro z hz
  have hz' := hz.trans hr'
  have hsmall : dist x (B.φ x z) < u := by
    apply (hc x z hz').trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ B.posA).mp ((hz.trans (min_le_right _ _)).trans_lt
      (half_lt_self (div_pos hu B.posA)))
  obtain ⟨w,hw,_,hb⟩ := hl _ _ (hf hsmall)
  have h₁ := ht x z hz'
  rw [(he x z hz' w hb).mp hw.symm,NNReal.coe_one,one_mul] at h₁
  exact (norm_le_norm_add_norm_sub' (B.linearStep x z) w).trans
    (add_le_add hb ((norm_sub_rev _ _).trans_le (h₁.trans hz)))

/-- Short secants admit a simultaneous estimate in both metric and
linear coordinates. -/
theorem ambient_secants {ε : ℝ≥0} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y, dist x y < δ → ∃ z w,
      dist x y ≤ B.A * ‖z‖ ∧ ‖z‖ ≤ B.B * dist x y ∧
      dist (f x) (f y) ≤ B.A * ‖w‖ ∧ ‖w‖ ≤ B.B * dist (f x) (f y) ∧
      ‖w - B.linearStep x z‖ ≤ ε * ‖z‖ := by
  obtain ⟨R,hR,hc,heq,ht⟩ := B.ambient_control he
  obtain ⟨u,hu,hl⟩ := B.small_lifts hR
  obtain ⟨v,hv,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) u hu
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro x y hxy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hxy
  obtain ⟨z,hz,hz',hz''⟩ := hl x y h₁
  obtain ⟨w,hw,hw',hw''⟩ := hl _ _ (hf h₂)
  refine ⟨z,w,?_,hz',?_,hw',?_⟩
  · exact (congrArg (dist x) hz).symm.trans_le (hc x z hz'')
  · exact (congrArg (dist (f x)) hw).symm.trans_le (hc (f x) w hw'')
  · have h₃ := (heq x z hz'' w hw'').mp (by rw [hz,hw])
    rw [← h₃]
    exact ht x z hz''

omit [CompactSpace M] in
private theorem local_of_short_dist {g : M → M} {δ L : ℝ} (hδ : 0 < δ) (hl : 0 ≤ L)
    (hs : ∀ x y, dist x y < δ → dist (g x) (g y) ≤ L * dist x y) : LocallyLipschitz g := by
  intro p
  refine ⟨⟨L,hl⟩,ball p (δ/2),ball_mem_nhds p (half_pos hδ),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  exact hs x y (by linarith [dist_triangle_right x y p,mem_ball.mp hx,mem_ball.mp hy])

include B in
/-- Forward local Lipschitz continuity follows from the block germs
alone, with no regularity of the stable frame. -/
theorem ambient_forward : LocallyLipschitz f := by
  obtain ⟨L,hL,hb⟩ := B.linear_upper
  obtain ⟨δ,hδ,hs⟩ := B.ambient_secants (ε := 1) zero_lt_one
  have hA := B.posA
  have hB := B.posB
  apply local_of_short_dist hδ (show 0 ≤ B.A * (L + 1) * B.B by positivity)
  intro x y hxy
  obtain ⟨z,w,_,hz,hw,_,herr⟩ := hs x y hxy
  rw [NNReal.coe_one,one_mul] at herr
  have ht : ‖w‖ ≤ (L+1) * ‖z‖ := by
    linarith [norm_le_norm_add_norm_sub' w (B.linearStep x z),hb x z]
  exact hw.trans ((mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) hA.le).trans_eq (by ring))

variable [FiniteDimensional ℝ E] (J : M → M → E ≃ₗᵢ[ℝ] E)
    (hJ : FiberCocycle.ContinuousInFrames (g := ⇑f) (V := fun _ => E) B.stable J)
include B J hJ

/-- Compactness is used only on the scalar inverse norm. The choice of
the diagonal frame need not be continuous. -/
theorem linear_lower :
    ∃ K > (0 : ℝ), ∀ x z, ‖z‖ ≤ K * ‖B.linearStep x z‖ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  have hc : Continuous (fun x => ‖(B.stable x).symm.toContinuousLinearMap‖) :=
    hJ.inverse_norm f.continuous 1
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let K := max 1 (max D (B.a : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,hK,fun x z => ?_⟩
  have h₁ : ‖(B.stable x).symm.toContinuousLinearMap‖ ≤ K := by
    have h := hD x (mem_univ _)
    rw [norm_norm] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : ‖(B.Q x (f x)).symm.toContinuousLinearMap‖ ≤ K :=
    (B.germ x).self_of_nhds.2.1.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu := (B.stable x).symm.toContinuousLinearMap.le_opNorm (B.stable x z.1)
  have hv := (B.Q x (f x)).symm.toContinuousLinearMap.le_opNorm (B.Q x (f x) z.2)
  rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hu hv
  exact max_le (hu.trans (mul_le_mul h₁ (norm_fst_le (B.linearStep x z)) (norm_nonneg _) hK.le))
    (hv.trans (mul_le_mul h₂ (norm_snd_le (B.linearStep x z)) (norm_nonneg _) hK.le))

/-- Absorb the error using a tolerance fixed only after the inverse
linear bound has been chosen. -/
theorem ambient_inverse : LocallyLipschitz f.symm := by
  obtain ⟨K,hK,hb⟩ := B.linear_lower J hJ
  let ε : ℝ≥0 := ⟨1 / (2*K), by positivity⟩
  obtain ⟨δ,hδ,hs⟩ := B.ambient_secants (ε := ε) (NNReal.coe_pos.mp (by
    change 0 < 1 / (2*K); positivity))
  obtain ⟨u,hu,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) δ hδ
  have hA := B.posA
  have hB := B.posB
  apply local_of_short_dist hu (show 0 ≤ B.A * (2*K) * B.B by positivity)
  intro x y hxy
  obtain ⟨z,w,hz,_,_,hw,herr⟩ := hs _ _ (hf hxy)
  rw [f.apply_symm_apply,f.apply_symm_apply] at hw
  let T := B.linearStep (f.symm x)
  have ht : ‖T z‖ ≤ ‖w‖ + ε * ‖z‖ :=
    (norm_le_norm_add_norm_sub' (T z) w).trans
      (add_le_add le_rfl ((norm_sub_rev _ _).trans_le herr))
  have he : K * ε = 1 / (2 : ℝ) := by
    change K * (1 / (2*K)) = _
    field_simp
  have h₁ : ‖z‖ ≤ 2*K * ‖w‖ := by
    have h₂ := (hb (f.symm x) z).trans (mul_le_mul_of_nonneg_left ht hK.le)
    rw [mul_add, ← mul_assoc K (ε : ℝ),he] at h₂
    linarith
  exact hz.trans ((mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left hw (by positivity))) hA.le).trans_eq (by ring))

/-- Both ambient Lipschitz hypotheses of the block criterion follow from
the coordinate fields and regularity of the stable step. -/
theorem ambient_lipschitz : LocallyLipschitz f ∧ LocallyLipschitz f.symm :=
  ⟨B.ambient_forward,B.ambient_inverse J hJ⟩

end OneSided.BlockCharts
