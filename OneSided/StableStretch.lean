module

public import OneSided.StableLimit

/-!
# Actual stable stretching, without a choice of chart

The limiting stable distortion exponent is homogeneous under positive
powers. Its vanishing is equivalent to the forward comparison of
lengths of contracting vectors, even if the contracting spaces have
different dimensions at different points.
-/

@[expose] public section

open Bundle Filter Function Manifold Topology Set Real
open scoped ContDiff

namespace OneSided

namespace FiberCocycle

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem scaled_norm (A : X →L[ℝ] Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u, a * ‖A u‖ ≤ b * ‖u‖) : a * ‖A‖ ≤ b := by
  rw [← Real.norm_of_nonneg ha,← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun u => ?_
  rw [smul_apply,norm_smul,Real.norm_of_nonneg ha]
  exact h u

/-- A comparison of lengths for a linear equivalence between two
different fibers is exactly a condition number estimate. -/
theorem condition_le_iff_stretch (A : X ≃L[ℝ] Y) {K : ℝ} (hK : 0 ≤ K) :
    condition A ≤ K ↔ ∀ u v : X, ‖A u‖ * ‖v‖ ≤ K * (‖u‖ * ‖A v‖) := by
  constructor
  · intro h u v
    have hv := A.symm.toContinuousLinearMap.le_opNorm (A v)
    rw [ContinuousLinearEquiv.coe_coe,A.symm_apply_apply] at hv
    apply (mul_le_mul (A.toContinuousLinearMap.le_opNorm u) hv
      (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · intro h
    refine scaled_norm A.symm.toContinuousLinearMap (norm_nonneg _) hK fun v => ?_
    rw [mul_comm]
    refine scaled_norm A.toContinuousLinearMap (norm_nonneg _) (by positivity) fun u => ?_
    have hu := h u (A.symm v)
    rw [A.apply_symm_apply] at hu
    rw [mul_comm,mul_right_comm K,mul_assoc]
    exact hu

end FiberCocycle

namespace stableSpace

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

/-- Growth exponent of the actual stable condition numbers. -/
noncomputable def exponent (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :=
  limUnder atTop (fun n : ℕ => log (Ks hf hi n) / n)

variable [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

theorem tendsto_exponent (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    Tendsto (fun n : ℕ => log (Ks hf hi n) / n) atTop (𝓝 (exponent hf hi)) := by
  obtain ⟨a,ha⟩ := limit_exists hc hd hf hi
  rwa [exponent,ha.limUnder_eq]

theorem exponent_nonneg : 0 ≤ exponent hf hi :=
  ge_of_tendsto (tendsto_exponent hc hd hf hi)
    (.of_forall fun n => div_nonneg (log_Ks_nonneg hc hd n) (Nat.cast_nonneg _))

theorem equation11_iff_exponent_zero : Equation11 hf hi ↔ exponent hf hi = 0 :=
  ⟨tendsto_nhds_unique (tendsto_exponent hc hd hf hi),
    fun h => by simpa only [Equation11,h] using tendsto_exponent hc hd hf hi⟩

theorem exponent_power {N : ℕ} (hN : 0 < N) :
    exponent (f := power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) = N * exponent hf hi := by
  have ht : Tendsto (fun n => N*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
  apply tendsto_nhds_unique (tendsto_exponent (f := power f N) (hc.iterate N) (hd.iterate N)
    (BlockCharts.mdiff_iterate I hf N) (BlockCharts.mdiff_iterate I hi N))
  apply (((tendsto_exponent hc hd hf hi).comp ht).const_mul (N : ℝ)).congr'
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Ks_power_of_bound hf hi hK hb hN,Nat.cast_mul]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  field_simp

/-- An exact finite-time estimate, including zero vectors and zero fibers. -/
theorem Ks_le_iff {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    Ks hf hi n ≤ K ↔ ∀ x, ∀ u ∈ stableVectors I f x, ∀ v ∈ stableVectors I f x,
      ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
      K * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖) := by
  constructor
  · intro h x u hu v hv
    exact (FiberCocycle.condition_le_iff_stretch (restriction hf hi n x) hK).mp
      ((le_Ks hc hd n x).trans h) ⟨u,hu⟩ ⟨v,hv⟩
  · intro h
    exact ciSup_le fun x =>
      (FiberCocycle.condition_le_iff_stretch (restriction hf hi n x) hK).mpr fun u v =>
        h x u.val u.property v.val v.property

/-- A chart-independent formulation of equation (1.1) using only forward
tangent iterates and the vectors they contract. -/
theorem equation11_iff_stretch : Equation11 hf hi ↔ StableRate I f := by
  constructor
  · intro h ε he
    filter_upwards [h.eventually_lt_const he,eventually_gt_atTop 0] with n hn hp
    apply (Ks_le_iff hc hd (hf := hf) (hi := hi) (exp_pos _).le n).mp
    rcases (Ks_nonneg hc hd (hf := hf) (hi := hi) n).eq_or_lt with h₀|h₀
    · rw [← h₀]
      exact (exp_pos _).le
    exact ((log_lt_iff_lt_exp h₀).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn)).le
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact .of_forall fun n => ha.trans_le
        (div_nonneg (log_Ks_nonneg hc hd n) (Nat.cast_nonneg _))
    · intro ε he
      filter_upwards [h _ (half_pos he),eventually_gt_atTop 0] with n hn hp
      have h₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hp
      apply (div_lt_iff₀ h₀).mpr
      rcases (Ks_nonneg hc hd (hf := hf) (hi := hi) n).eq_or_lt with hz|hz
      · rw [← hz,log_zero]
        exact mul_pos he h₀
      exact lt_of_le_of_lt ((log_le_iff_le_exp hz).mpr
        ((Ks_le_iff hc hd (exp_pos _).le n).mpr hn))
        (mul_lt_mul_of_pos_right (half_lt_self he) h₀)

theorem stretch_iff_power {N : ℕ} (hN : 0 < N) :
    StableRate I f ↔ StableRate I (power f N) := by
  let h := hc.mdifferentiable one_ne_zero
  let h' := hd.mdifferentiable one_ne_zero
  exact (equation11_iff_stretch (hf := h) (hi := h') hc hd).symm.trans
    ((equation11_iff_power hc hd hN).trans
      (equation11_iff_stretch (f := power f N) (hc.iterate N) (hd.iterate N)))

end stableSpace
end OneSided
