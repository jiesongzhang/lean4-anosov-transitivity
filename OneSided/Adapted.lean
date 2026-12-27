module

public import OneSided.RateSplit
public import OneSided.EnvelopeNorm
public import OneSided.Profiles
public import OneSided.BlockSelection
public import OneSided.Tempered

/-!
# Adapted heights and uniform return blocks

Take the supremum of the weighted past on the fast space and of the weighted
future on its complement. At each regular point the two heights dominate
the original norm together. Their Lipschitz constants have tempered growth
even when no integrability of the norm comparison function is known.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
namespace OneSided.RateSplit

variable {X M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace M]
  [MeasurableSpace M] {g : M ≃ₜ M} {D : LinearData g X} {μ : Measure M} (R : RateSplit D μ)

def u := envNorm R.U
def v := envNorm R.V
def b (x : M) : ℝ := max 1 (max (envSize R.U x) (envSize R.V x))

theorem b_one (x : M) : 1 ≤ R.b x := le_max_left _ _
theorem bu (x : M) : envSize R.U x ≤ R.b x := (le_max_left _ _).trans (le_max_right _ _)
theorem bv (x : M) : envSize R.V x ≤ R.b x := (le_max_right _ _).trans (le_max_right _ _)

structure Good (x : M) : Prop where
  dominates : ∀ z, ‖z‖ ≤ R.u x z + R.v x z
  start : ∃ z, 0 < R.u x z ∧ R.v x z ≤ R.u x z
  grows : ∀ z, R.r * R.u x z ≤ R.u (g x) (D.F x z)
  upper : ∀ z, R.v (g x) (D.F x z) ≤ R.s * R.v x z

variable [FiniteDimensional ℝ X]

theorem boundedU (x : M) : BddAbove (range fun n => ‖R.U n x‖) := by
  let := FiniteDimensional.completeSpace ℝ X
  exact envSize_bddAbove (fun z => (R.past_norm x z).bddAbove_range)

theorem boundedV (x : M) : BddAbove (range fun n => ‖R.V n x‖) := by
  let := FiniteDimensional.completeSpace ℝ X
  exact envSize_bddAbove (fun z => (R.future_norm x z).bddAbove_range)

theorem u_le (x : M) (z : X) : R.u x z ≤ R.b x * ‖z‖ :=
  (envNorm_le R.boundedU x z).trans (mul_le_mul_of_nonneg_right (R.bu x) (norm_nonneg _))

theorem v_le (x : M) (z : X) : R.v x z ≤ R.b x * ‖z‖ :=
  (envNorm_le R.boundedV x z).trans (mul_le_mul_of_nonneg_right (R.bv x) (norm_nonneg _))

theorem perturb (x : M) (y z : X) :
    |R.u x y - R.u x z| ≤ R.b x * ‖y - z‖ ∧
    |R.v x y - R.v x z| ≤ R.b x * ‖y - z‖ :=
  ⟨(envNorm_sub R.boundedU x y z).trans
    (mul_le_mul_of_nonneg_right (R.bu x) (norm_nonneg _)),
   (envNorm_sub R.boundedV x y z).trans
    (mul_le_mul_of_nonneg_right (R.bv x) (norm_nonneg _))⟩

theorem ae_good : ∀ᵐ x ∂μ, R.Good x := by
  filter_upwards [R.regular] with x hx
  obtain ⟨hs,⟨z,hz,hqz⟩,hp,hq⟩ := hx
  have hd (w : X) : ‖w‖ ≤ R.u x w + R.v x w := by
    have h := add_le_add (le_envNorm R.boundedU 0 x w) (le_envNorm R.boundedV 0 x w)
    simp only [U,V,LinearData.backward,travel,pow_zero,one_smul,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h
    exact ((congrArg norm (hs w)).symm.le.trans (norm_add_le _ _)).trans h
  refine ⟨hd, ?_, ?_, ?_⟩
  · have hzero : R.v x z ≤ 0 := by
      apply ciSup_le
      intro n
      simp [V,hqz]
    have hu : 0 < R.u x z := by linarith only [hd z, hzero, norm_pos_iff.mpr hz]
    exact ⟨z, hu, hzero.trans hu.le⟩
  · intro w
    unfold u envNorm
    rw [Real.mul_iSup_of_nonneg (zero_le_one.trans R.fast.le)]
    apply ciSup_le
    intro n
    rw [← R.U_step hp]
    exact le_envNorm R.boundedU (n+1) (g x) _
  · intro w
    apply ciSup_le
    intro n
    rw [R.V_step hq]
    exact mul_le_mul_of_nonneg_left (le_envNorm R.boundedV _ x w) R.slow.le

/-- Changing the base point by one step costs a fixed factor. Only the
upper bound on the increment of log b is used for tempering. -/
theorem comparison_step : ∃ H : ℝ, 1 ≤ H ∧ ∀ᵐ x ∂μ, R.b (g x) ≤ H * R.b x := by
  have hr := zero_lt_one.trans R.fast
  let A := max D.H R.r
  have hA : 1 ≤ A := D.hH.trans (le_max_left _ _)
  have hH := zero_lt_one.trans_le D.hH
  have ha := zero_lt_one.trans_le hA
  have h₁ : 1 ≤ A * D.H := one_le_mul_of_one_le_of_one_le hA D.hH
  refine ⟨A * D.H,h₁,?_⟩
  filter_upwards [R.regular] with x hx
  obtain ⟨_,_,hp,hq⟩ := hx
  have hb := zero_lt_one.trans_le (R.b_one x)
  have hbound (T : X →L[ℝ] X) (ht : ∀ z, ‖T (D.F x z)‖ ≤ A * (R.b x * ‖z‖)) :
      ‖T‖ ≤ A * D.H * R.b x := by
    apply T.opNorm_le_bound (by positivity)
    intro w
    have h := ht (D.I x w)
    rw [D.right] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (D.inverse_bound x w) hb.le) ha.le).trans_eq (by ring))
  apply max_le (one_le_mul_of_one_le_of_one_le h₁ (R.b_one x))
  refine max_le (ciSup_le (fun n => hbound _ ?_)) (ciSup_le (fun n => hbound _ ?_))
  · intro z
    cases n with
    | zero =>
      simp only [U,LinearData.backward,travel,pow_zero,one_smul,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hp]
      have h0 := (le_envNorm R.boundedU 0 x z).trans (R.u_le x z)
      simp only [U,LinearData.backward,travel,pow_zero,one_smul,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h0
      exact (D.forward_bound x _).trans (mul_le_mul (le_max_left _ _) h0 (norm_nonneg _) ha.le)
    | succ n =>
      rw [R.U_step hp]
      exact mul_le_mul (le_max_right _ _) ((le_envNorm R.boundedU n x z).trans
        (R.u_le x z)) (norm_nonneg _) ha.le
  · intro z
    rw [R.V_step hq]
    exact mul_le_mul (R.gap.le.trans (le_max_right _ _))
      ((le_envNorm R.boundedV _ x z).trans (R.v_le x z)) (norm_nonneg _) ha.le

variable [BorelSpace M] [IsProbabilityMeasure μ]

/-- Work inside one measurable coordinate choice and make the two adapted
heights uniformly close in every direction at both endpoints. -/
theorem block (hg : MeasurePreserving g μ μ) (label : M → ℕ) (hl : Measurable label)
    {q ε : ℝ} (hq : 1 < q) (he : 0 < ε) (he' : ε < 1) :
    ∃ K : Set M, MeasurableSet K ∧ 0 < μ K ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ x ∈ K, ∀ i : ℕ, R.Good (g^[i] x)) ∧
      (∀ x ∈ K, ∀ n : ℕ, g^[n] x ∈ K → ∀ i ≤ n, R.b (g^[i] x) ≤ B * q ^ min i (n-i)) ∧
      ∀ x ∈ K, ∀ y ∈ K, label x = label y ∧ ∀ z,
        |R.u x z - R.u y z| ≤ ε * ‖z‖ ∧ |R.v x z - R.v y z| ≤ ε * ‖z‖ := by
  obtain ⟨φ,hφ,hcl⟩ := profile_pair R.u R.v
    (envNorm_measurable R.meas_U) (envNorm_continuous R.boundedU) (envNorm_smul R.U)
    (envNorm_measurable R.meas_V) (envNorm_continuous R.boundedV) (envNorm_smul R.V)
  have hb : Measurable R.b :=
    measurable_const.max ((envSize_measurable R.meas_U).max (envSize_measurable R.meas_V))
  obtain ⟨H,hH,hs⟩ := R.comparison_step
  have ht := ae_tempered hg hb (ae_of_all _ R.b_one) hH hs hq
  have ht' : ∀ᵐ x ∂μ, ∃ A : ℝ, ∀ n : ℕ, R.b (g^[n] x) ≤ A * q^n ∧
      R.b (g.symm^[n] x) ≤ A * q^n := by
    filter_upwards [ht] with x hx
    exact ⟨_,hx.choose_spec.2⟩
  have hgood : ∀ᵐ x ∂μ, ∀ i : ℕ, R.Good (g^[i] x) :=
    ae_all_iff.mpr fun i => (hg.iterate i).quasiMeasurePreserving.ae R.ae_good
  obtain ⟨K,hm,hk,B,hB,hg',hu,hnear⟩ :=
    select_block hb hq ht' (hl.prodMk hφ).aemeasurable hgood he
  refine ⟨K,hm,hk,B,hB,hg',fun x hx n hn i hi => block_middle hu hx hn hi,?_⟩
  intro x hx y hy
  have h := hnear x hx y hy
  simp only [Prod.dist_eq, max_le_iff] at h
  have heq : label x = label y := by
    by_contra hne
    have hnat := h.1.trans_lt he'
    rw [Nat.dist_eq] at hnat
    have hh : (1 : ℤ) ≤ |Int.subNatNat (label x) (label y)| := by
      rw [Int.subNatNat_eq_coe, abs_eq_max_neg]; omega
    exact hnat.not_ge (by exact_mod_cast hh)
  refine ⟨heq, fun z => ?_⟩
  have hmul := mul_le_mul_of_nonneg_right h.2 (norm_nonneg z)
  exact ⟨(hcl x y z).1.trans hmul, (hcl x y z).2.trans hmul⟩

end OneSided.RateSplit
