module

public import OneSided.HolonomyProduct

/-!
# Linear holonomy under one-sided subexponential distortion

The slowly growing distortion is paid for by the contracting unstable
distance raised to the Hölder exponent. A direct induction keeps all
finite approximants bounded. The radius is chosen uniformly, before
either point or either leaf is fixed.
-/

@[expose] public section
open Function Filter Set Topology

namespace OneSided

theorem Subexp.geometric_decay {D : ℕ → ℝ} (h : Subexp D) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) :
    ∃ R q : ℝ, 0 < R ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, D n * b ^ n ≤ R * q ^ n := by
  have ht : Tendsto (fun t : ℝ => Real.exp t * b) (𝓝[>] 0) (𝓝 b) := by
    simpa only [Real.exp_zero,one_mul] using
      ((Real.continuous_exp.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul_const b)
  obtain ⟨t,ht₀,ht₁⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_lt_const hb')).exists
  obtain ⟨a,ha⟩ := h t ht₀
  refine ⟨Real.exp a,Real.exp t * b,Real.exp_pos _,mul_nonneg (Real.exp_pos _).le hb,ht₁,fun n => ?_⟩
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb n)
  rcases le_or_gt (D n) 0 with hn | hn
  · exact hn.trans (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.log_le_iff_le_exp hn,mul_comm (n : ℝ)]
  exact ha n

namespace LinearSpeed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem norm_le_norm_add_dist (a b : E) : ‖a‖ ≤ ‖b‖ + dist a b := by
  simpa only [dist_zero_left] using dist_triangle_right (0 : E) a b

omit [NormedSpace ℝ E] in
/-- Finite control of relative errors up to a stopping time. -/
theorem relative_bound (v : ℕ → E) {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (n : ℕ)
    (h : ∀ i < n, dist (v i) (v (i+1)) ≤ ‖v i‖ * (ε * (1-r) / 2 * r ^ i)) :
    dist (v 0) (v n) ≤ ‖v 0‖ * (ε * (1-r ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hu : ‖v n‖ ≤ 2 * ‖v 0‖ := by
      have hv := norm_le_norm_add_dist (v n) (v 0)
      rw [dist_comm] at hv
      have hε := mul_le_of_le_one_right he
        (sub_le_self (1 : ℝ) (pow_nonneg hr n))
      linarith only [hi,hv,mul_le_mul_of_nonneg_left (hε.trans he') (norm_nonneg (v 0))]
    apply (dist_triangle _ (v n) _).trans
    refine (add_le_add hi ((h n (Nat.lt_succ_self n)).trans
      (mul_le_mul_of_nonneg_right hu (by have := sub_pos.mpr hr'; positivity)))).trans_eq ?_
    rw [pow_succ]; ring

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A small perturbation of an isometry is invertible, with both the
condition number and the inverse norm bounded by two. -/
theorem near_isometry (I : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E)
    (h : dist (I : E →L[ℝ] E) T ≤ 1/4) :
    ∃ A : E ≃L[ℝ] E, A.toContinuousLinearMap = T ∧ distortion A ≤ 2 ∧
      ‖A.symm.toContinuousLinearMap‖ ≤ 2 := by
  have hlo (v : E) : ‖v‖ ≤ 4 / 3 * ‖T v‖ := by
    rw [dist_comm,dist_eq_norm] at h
    have hw := (norm_le_insert (T v) (I v)).trans
      (add_le_add le_rfl ((T - (I : E →L[ℝ] E)).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg v))))
    rw [I.norm_map] at hw
    linarith only [hw]
  have hinj : Injective T.toLinearMap := by
    intro v w hv
    change T v = T w at hv
    have he := hlo (v-w)
    rw [map_sub,hv,sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  let A := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hi : ‖A.symm.toContinuousLinearMap‖ ≤ 4/3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    change ‖A.symm v‖ ≤ _
    have he : ‖A.symm v‖ ≤ 4/3 * ‖A (A.symm v)‖ := hlo (A.symm v)
    rwa [A.apply_symm_apply] at he
  have hu : ‖A.toContinuousLinearMap‖ ≤ 5/4 := by
    have h₁ := norm_le_norm_add_dist T (I : E →L[ℝ] E)
    rw [dist_comm,I.norm_toContinuousLinearMap] at h₁
    change ‖T‖ ≤ _
    linarith only [h₁,h]
  exact ⟨A,rfl,(mul_le_mul hu hi (norm_nonneg _) (by norm_num)).trans (by norm_num),
    hi.trans (by norm_num)⟩

theorem geometric_limit (I : E ≃ₗᵢ[ℝ] E) (u : ℕ → E →L[ℝ] E)
    (h0 : u 0 = (I : E →L[ℝ] E)) {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/4)
    (h : ∀ i, dist (u i) (u (i+1)) ≤ ‖u i‖ * (ε * (1-r) / 2 * r ^ i)) :
    ∃ T : E ≃L[ℝ] E, Tendsto u atTop (𝓝 T.toContinuousLinearMap) ∧
      (∀ i : ℕ, dist (u i) T.toContinuousLinearMap ≤ ε * r ^ i) ∧
      distortion T ≤ 2 ∧ ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧ ‖T.toContinuousLinearMap‖ ≤ 1+ε := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs : ∀ i, dist (u i) (u (i+1)) ≤ ε * (1-r) * r ^ i := by
    intro i
    have hi := relative_bound u hr hr' he (he'.trans (by norm_num)) i (fun j _ => h j)
    have hu := norm_le_norm_add_dist (u i) (u 0)
    rw [h0,I.norm_toContinuousLinearMap] at hi hu
    rw [dist_comm] at hu
    have hb : ‖u i‖ ≤ 2 := by
      have hε := mul_le_of_le_one_right he
        (sub_le_self (1 : ℝ) (pow_nonneg hr i))
      linarith only [hi,hu,hε,he']
    exact (h i).trans ((mul_le_mul_of_nonneg_right hb
      (by have := sub_pos.mpr hr'; positivity)).trans_eq (by ring))
  obtain ⟨T,hT⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr' hs)
  have ht (i) : dist (u i) T ≤ ε * r ^ i := by
    apply (dist_le_of_le_geometric_of_tendsto _ _ hr' hs hT i).trans_eq
    rw [mul_right_comm, mul_div_cancel_right₀ _ (sub_pos.mpr hr').ne']
  have hne := ht 0
  rw [h0,pow_zero,mul_one] at hne
  have hu := norm_le_norm_add_dist T (I : E →L[ℝ] E)
  rw [dist_comm,I.norm_toContinuousLinearMap] at hu
  obtain ⟨A,rfl,ha,hb⟩ := near_isometry I T (hne.trans he')
  exact ⟨A,hT,ht,ha,hb,hu.trans (add_le_add le_rfl hne)⟩

end LinearSpeed

/-- One scale works for every finite or infinite chain of errors. -/
theorem Subexp.relative_scale {D : ℕ → ℝ} (h : Subexp D) {b α K ε : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (ha : 0 < α) (hK : 0 ≤ K) (he : 0 < ε) :
    ∃ δ q : ℝ, 0 < δ ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ n : ℕ, ∀ a d : ℝ, 0 ≤ a → a ≤ D n → 0 ≤ d → d ≤ b ^ n * δ →
        a * K * d ^ α ≤ ε * (1-q) / 2 * q ^ n := by
  obtain ⟨R,q,hR,hq,hq',hg⟩ := h.geometric_decay
    (Real.rpow_nonneg hb α) (Real.rpow_lt_one hb hb' ha)
  have ht : Tendsto (fun t : ℝ => R*K*t^α) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using (hi.rpow_const_nhds_zero ha).const_mul (R*K)
  obtain ⟨δ,hδ,hs⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (half_pos (mul_pos he (sub_pos.mpr hq'))))).exists
  change 0 < δ at hδ
  refine ⟨δ,q,hδ,hq,hq',fun n a d h₀ hd hd₀ hu => ?_⟩
  have hp : (b^n : ℝ) ^ α = (b^α)^n := by
    rw [← Real.rpow_natCast_mul hb,mul_comm,Real.rpow_mul_natCast hb]
  have h₁ := Real.rpow_le_rpow hd₀ hu ha.le
  rw [Real.mul_rpow (pow_nonneg hb n) hδ.le,hp] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hd
    (pow_nonneg (Real.rpow_nonneg hb α) n)).trans (hg n)
  calc
    _ ≤ a*K*((b^α)^n*δ^α) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = a*(b^α)^n * (K*δ^α) := by ring
    _ ≤ R*q^n * (K*δ^α) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = R*K*δ^α * q^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs.le (pow_nonneg hq n)

namespace Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {f : M ≃ₜ M}
  {N : ℕ} {C : Cocycle (⇑f) E} (H : C.StepCharts)

/-- Uniform geometric convergence to a near-isometry over short
unstable legs of the chosen power, from the original cocycle alone. -/
theorem uniform_holonomy (hf : LocallyLipschitz f) (h11 : C.Equation11)
    (U : PathAtlas (power f N).symm) {ε : ℝ} (he : 0 < ε) :
    ∃ δ q : ℝ, 0 < δ ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x y : M,
      Reach (power f N).symm U.θ δ x y → ∃ T : E ≃L[ℝ] E,
      Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap) atTop
        (𝓝 T.toContinuousLinearMap) ∧
      (∀ n : ℕ, dist (H.approx N x y n).toContinuousLinearMap
        T.toContinuousLinearMap ≤ ε * q ^ n) ∧
      distortion T ≤ 2 ∧ ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧
      ‖T.toContinuousLinearMap‖ ≤ 1 + ε := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨1,0,zero_lt_one,le_rfl,zero_lt_one,fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨K,ρ,hK,hρ,hc⟩ := H.compatible hf N
    let e := min ε (1/4)
    have he₀ : 0 < e := lt_min he (by norm_num)
    obtain ⟨δ,q,hδ,hq,hq',hs⟩ := ((C.subexp_of_eq11 h11).iterate N).relative_scale
      U.nonneg U.lt H.positive hK he₀
    refine ⟨min δ (ρ/2),q,lt_min hδ (half_pos hρ),hq,hq',fun x y hxy => ?_⟩
    let F (n : ℕ) := (H.approx N x y n).toContinuousLinearMap
    have h0 : F 0 = (H.identify x y : E →L[ℝ] E) := by
      unfold F; rw [H.approx_zero]
    have hu (n) : dist (F n) (F (n+1)) ≤ ‖F n‖ * (e * (1-q) / 2 * q ^ n) := by
      have hd := (hxy.estimate (n+1)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one U.nonneg U.lt.le
          (Nat.le_succ n)) hxy.nonneg)
      have hr := hd.trans_lt ((mul_le_of_le_one_left hxy.nonneg
        (pow_le_one₀ U.nonneg U.lt.le)).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hρ)))
      apply (H.increment hc hK x y n hr).trans
      refine mul_le_mul_of_nonneg_left (hs n _ _ (by unfold distortion; positivity)
        (C.dist_le_envelope _ le_rfl) dist_nonneg (hd.trans ?_)) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg U.nonneg n)
    obtain ⟨T,ht,hb,hd,hi,hl⟩ := LinearSpeed.geometric_limit _ F h0 hq hq' he₀.le
      (min_le_right _ _) hu
    exact ⟨T,ht,fun n => (hb n).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hq n)),hd,hi,
      hl.trans (add_le_add le_rfl (min_le_left _ _))⟩

end Cocycle.StepCharts
end OneSided
