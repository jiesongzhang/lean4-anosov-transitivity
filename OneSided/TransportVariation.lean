module

public import OneSided.HolonomyStop

/-!
# Moving identifications need only small oscillation near the diagonal

Freeze the identification at a late inverse time, keeping both products
variable. The frozen expression is continuous. Changing it back costs at
most three times the distortion envelope times the oscillation of the
identification. A power bound at the diagonal suffices, even for frames
that are discontinuous away from it.
-/

@[expose] public section
open Filter Function Metric Topology Set

namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M ≃ₜ M} {C : Cocycle (⇑f) E} (H : C.StepCharts) {N : ℕ}
    {U : PathAtlas (power f N).symm} {δ : ℝ}

/-- Approximate consistency around shrinking quadrilaterals. -/
def DiagonalControl : Prop :=
  ∃ ρ K α : ℝ, 0 < ρ ∧ 0 ≤ K ∧ 0 < α ∧ ∀ x y : M, ∀ r : ℝ, dist x y < r → r < ρ →
    ∀ᶠ p : M × M in 𝓝 (x,y),
      dist (H.fixed x y p.1 p.2 (H.identify p.1 p.2).toContinuousLinearEquiv).toContinuousLinearMap
        (H.identify x y : E →L[ℝ] E) ≤ K * r^α

theorem Coherent.diagonalControl {H : C.StepCharts} (hc : H.Coherent) :
    H.DiagonalControl := by
  obtain ⟨ρ,hρ,h⟩ := hc
  refine ⟨ρ,1,1,hρ,zero_le_one,zero_lt_one,fun x y r hr hρ => ?_⟩
  have ht := (h x y (hr.trans hρ)).tendsto
  rw [H.fixed_center] at ht
  filter_upwards [ht.eventually (ball_mem_nhds _ (dist_nonneg.trans_lt hr))] with p hp
  rw [Real.rpow_one,one_mul]
  exact (mem_ball.mp hp).le

private theorem product_error (X Y I J : E ≃L[ℝ] E) :
    dist ((X.symm.trans I).trans Y).toContinuousLinearMap
      ((X.symm.trans J).trans Y).toContinuousLinearMap ≤
      ‖Y.toContinuousLinearMap‖ * ‖X.symm.toContinuousLinearMap‖ *
        dist I.toContinuousLinearMap J.toContinuousLinearMap := by
  rw [dist_eq_norm,dist_eq_norm]
  let A := I.toContinuousLinearMap - J.toContinuousLinearMap
  have h : ((X.symm.trans I).trans Y).toContinuousLinearMap -
      ((X.symm.trans J).trans Y).toContinuousLinearMap =
      Y.toContinuousLinearMap.comp (A.comp X.symm.toContinuousLinearMap) := by
    ext v
    simp [A]
  rw [h]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
  rw [mul_comm ‖A‖,← mul_assoc]

theorem fixed_inverse_norm (x y p q : M) (T : E ≃L[ℝ] E) :
    ‖(H.fixed x y p q T).symm.toContinuousLinearMap‖ =
    ‖T.symm.toContinuousLinearMap‖ := by
  have e : (H.fixed x y p q T).symm = H.fixed y x q p T.symm := by
    ext v
    simp [fixed]
  rw [e,H.fixed_norm]

variable [FiniteDimensional ℝ E]

/-- Compare a variable pair with the center identification at inverse
time n, using the actual two products at the variable pair. -/
def frozen (N n : ℕ) (x y p q : M) : E ≃L[ℝ] E :=
  let h := (power f N).symm^[n]
  let X := H.fixed (h x) x (h p) p (C.block N n (h p))
  let Y := H.fixed (h y) y (h q) q (C.block N n (h q))
  (X.symm.trans (H.identify (h x) (h y)).toContinuousLinearEquiv).trans Y

omit [FiniteDimensional ℝ E] in
theorem frozen_center (N n : ℕ) (x y : M) :
    H.frozen N n x y x y = H.approx N x y n := by
  simp only [frozen,fixed_center,approx]

theorem frozen_continuous (N n : ℕ) (x y : M) :
    ContinuousAt (fun p : M × M => (H.frozen N n x y p.1 p.2).toContinuousLinearMap) (x,y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hx := (FiberCocycle.continuousAt_symm_of_forward (H.fixed_back N n x)).comp'
    (x := (x,y)) continuous_fst.continuousAt
  have hy := (H.fixed_back N n y).comp' (x := (x,y)) continuous_snd.continuousAt
  let h := (power f N).symm^[n]
  have ht := hy.clm_comp ((continuousAt_const (y :=
    (H.identify (h x) (h y)).toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp hx)
  apply ht.congr_of_eventuallyEq
  exact Eventually.of_forall (fun _ => rfl)

variable [CompactSpace M]

omit [FiniteDimensional ℝ E] in
theorem frozen_dist (N n : ℕ) (x y p q : M)
    (hA : ‖(H.approx N p q n).toContinuousLinearMap‖ ≤ 3) :
    let h := (power f N).symm^[n]
    dist (H.fixed x y p q (H.approx N p q n)).toContinuousLinearMap
      (H.frozen N n x y p q).toContinuousLinearMap ≤
      3 * C.envelope (N*n) * dist
        (H.fixed (h x) (h y) (h p) (h q)
          (H.identify (h p) (h q)).toContinuousLinearEquiv).toContinuousLinearMap
        (H.identify (h x) (h y) : E →L[ℝ] E) := by
  let h := (power f N).symm^[n]
  let X := C.block N n (h p)
  let Y := C.block N n (h q)
  have hy : ‖Y.toContinuousLinearMap‖ ≤ 3 * ‖X.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact (H.bound_image N n p q v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _))
  have hbound : ‖Y.toContinuousLinearMap‖ * ‖X.symm.toContinuousLinearMap‖ ≤
      3 * C.envelope (N*n) := by
    apply (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (C.dist_le_envelope (h p) le_rfl) (by norm_num)
  dsimp only [approx,frozen]
  rw [H.fixed_comp (a := h x) (b := h y)]
  apply (product_error _ _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [H.fixed_norm,H.fixed_inverse_norm]
  exact hbound

variable {H} [Nontrivial E]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem small_cost (h11 : C.Equation11) (U : PathAtlas (power f N).symm)
    {x y : M} (hxy : Reach (power f N).symm U.θ δ x y)
    {ρ K α ε : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℝ,
      dist ((power f N).symm^[n] x) ((power f N).symm^[n] y) < r ∧ r < ρ ∧
      3 * C.envelope (N*n) * (K * r^α) ≤ ε := by
  have : Nonempty M := ⟨x⟩
  have hd := hxy.nonneg
  have hb : 0 < U.θ := by
    by_contra! h
    exact (zero_lt_one.trans_le U.product).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans U.H_ge) h)
  have hl := ((C.subexp_of_eq11 h11).iterate N).small_ratio
    (Real.rpow_nonneg hb.le α) (Real.rpow_lt_one hb.le U.lt ha)
    (3*K*(δ+1)^α) (by positivity) he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le U.lt).mul_const (δ+1)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const hρ,hl] with n hn h
  refine ⟨U.θ ^ n * (δ+1),(hxy.estimate n).trans_lt
    (mul_lt_mul_of_pos_left (by linarith) (pow_pos hb n)),hn,?_⟩
  rw [Real.mul_rpow (pow_nonneg hb.le n) (by positivity),
    ← Real.rpow_natCast_mul hb.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hb.le]
  rw [one_pow,one_mul] at h
  exact le_trans (le_of_eq (by ring)) h

/-- Uniform control of late approximants without continuity of any
individual approximant away from the diagonal. -/
theorem UniformTail.near_of_diagonal (ht : H.UniformTail N U δ)
    (h11 : C.Equation11) (hc : H.DiagonalControl)
    {x y : M} {T : E ≃L[ℝ] E} (hxy : Reach (power f N).symm U.θ δ x y)
    (hT : Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap)) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ p : M × M in 𝓝 (x,y), Reach (power f N).symm U.θ δ p.1 p.2 →
      ∀ n ≥ k, dist (H.fixed x y p.1 p.2 (H.approx N p.1 p.2 n)).toContinuousLinearMap
        T.toContinuousLinearMap ≤ ε := by
  obtain ⟨ρ,K,α,hρ,hK,ha,hw⟩ := hc
  obtain ⟨q,hq,hq',hu⟩ := ht
  have hp : 0 < ε/5 := by positivity
  obtain ⟨k,⟨r,hr,hr',hk⟩,hqk,hk'⟩ := ((small_cost h11 U hxy hρ hK ha hp).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually_lt_const hp).and
      (hT.eventually (ball_mem_nhds _ hp)))).exists
  refine ⟨k,?_⟩
  let v := (power f N).symm^[k]
  have hv : Continuous v := (power f N).symm.continuous.iterate k
  have hmove := ((hv.tendsto x).prodMap_nhds (hv.tendsto y)).eventually (hw _ _ r hr hr')
  have hf := (H.frozen_continuous N k x y).tendsto
  rw [H.frozen_center] at hf
  filter_upwards [hmove,hf.eventually (ball_mem_nhds _ hp)] with p hm hf'
  intro h n hn
  obtain ⟨V,_,hv,_⟩ := hu _ _ h
  have h₁ := (dist_triangle_right (H.approx N p.1 p.2 n).toContinuousLinearMap
    (H.approx N p.1 p.2 k).toContinuousLinearMap V.toContinuousLinearMap).trans
      (add_le_add ((hv n).trans (pow_le_pow_of_le_one hq hq'.le hn)) (hv k))
  have h₂ := H.frozen_dist N k x y p.1 p.2
    (UniformTail.norm_le (H := H) ⟨q,hq,hq',hu⟩ h k)
  have hD : 0 ≤ 3*C.envelope (N*k) := mul_nonneg (by norm_num)
    ((zero_le_one.trans (distortion_ge_one _)).trans (C.dist_le_envelope p.1 le_rfl))
  have h₃ := h₂.trans ((mul_le_mul_of_nonneg_left hm hD).trans hk)
  apply (dist_triangle _ (H.fixed x y p.1 p.2 (H.approx N p.1 p.2 k)).toContinuousLinearMap _).trans
  rw [H.fixed_dist]
  apply (add_le_add h₁ ((dist_triangle _ _ _).trans (add_le_add h₃
    ((dist_triangle _ _ _).trans (add_le_add (mem_ball.mp hf').le (mem_ball.mp hk').le))))).trans
  linarith only [hqk]

end OneSided.Cocycle.StepCharts
