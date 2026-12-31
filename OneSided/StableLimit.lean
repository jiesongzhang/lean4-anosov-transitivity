module

public import OneSided.StablePowers
public import Mathlib.Analysis.Subadditive

/-!
# Existence of the stable distortion exponent

A compact continuously differentiable diffeomorphism has a well-defined
asymptotic distortion exponent on the subspaces of contracting tangent
vectors. The proof allows the rank to vary, and needs no regularity of
the family of subspaces. Positive powers multiply this limit by the
power. Consequently the implication for (1.1) also holds in reverse.
-/

@[expose] public section

open Bundle Filter Function Manifold Topology Set Real
open scoped ContDiff

namespace OneSided.stableSpace

section Norms
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem cond_nonneg (A : X ≃L[ℝ] Y) : 0 ≤ FiberCocycle.condition A :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem cond_bound (A : X ≃L[ℝ] Y) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hf : ∀ u, ‖A u‖ ≤ K * ‖u‖) (hi : ∀ u, ‖u‖ ≤ L * ‖A u‖) :
    FiberCocycle.condition A ≤ K * L := by
  refine mul_le_mul (A.toContinuousLinearMap.opNorm_le_bound hK hf)
    (A.symm.toContinuousLinearMap.opNorm_le_bound hL ?_) (norm_nonneg _) hK
  intro v
  have h := hi (A.symm v)
  rwa [A.apply_symm_apply] at h

private theorem cond_zero_or_one (A : X ≃L[ℝ] Y) :
    FiberCocycle.condition A = 0 ∨ 1 ≤ FiberCocycle.condition A := by
  rcases subsingleton_or_nontrivial X with h|h
  · have hz : A.toContinuousLinearMap = 0 := by
      ext v
      rw [Subsingleton.elim v 0,map_zero,zero_apply]
    left
    rw [FiberCocycle.condition,hz,norm_zero,zero_mul]
  · right
    have he : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X := by
      ext v
      exact A.symm_apply_apply v
    rw [FiberCocycle.condition,mul_comm,← ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := X),← he]
    exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem cond_composition {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : X ≃L[ℝ] Y) (B : Y ≃L[ℝ] Z) (D : X ≃L[ℝ] U)
    (h : ∀ v, ‖D v‖ = ‖B (A v)‖) :
    FiberCocycle.condition D ≤ FiberCocycle.condition B * FiberCocycle.condition A := by
  let T := A.trans B
  have he : FiberCocycle.condition D ≤ FiberCocycle.condition T := by
    apply cond_bound D (norm_nonneg _) (norm_nonneg _)
    · intro v
      rw [h]
      exact T.toContinuousLinearMap.le_opNorm v
    · intro v
      rw [h]
      have ht := T.symm.toContinuousLinearMap.le_opNorm (T v)
      rw [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] at ht
      exact ht
  have h₁ := B.toContinuousLinearMap.opNorm_comp_le A.toContinuousLinearMap
  have h₂ := A.symm.toContinuousLinearMap.opNorm_comp_le B.symm.toContinuousLinearMap
  exact he.trans ((mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq
    (by unfold FiberCocycle.condition; ring))

end Norms

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

theorem condition_add (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (m n : ℕ) (x : M) :
    FiberCocycle.condition (restriction hf hi (m+n) x) ≤
      FiberCocycle.condition (restriction hf hi m (f^[n] x)) *
      FiberCocycle.condition (restriction hf hi n x) := by
  apply cond_composition
  intro v
  change ‖mfderiv I I (f^[m+n]) x v.val‖ =
    ‖mfderiv I I (f^[m]) (f^[n] x) (mfderiv I I (f^[n]) x v.val)‖
  rw [iterate_add,mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hf m _)
      (BlockCharts.mdiff_iterate I hf n _)]

variable [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

private theorem bounded (n : ℕ) :
    BddAbove (range fun x => FiberCocycle.condition (restriction hf hi n x)) := by
  obtain ⟨K,hK,h₁⟩ := uniform_bound (hc.iterate n)
  obtain ⟨L,hL,h₂⟩ := uniform_bound (hd.iterate n)
  refine ⟨K*L,?_⟩
  rintro _ ⟨x,rfl⟩
  apply cond_bound _ (zero_le_one.trans hK) (zero_le_one.trans hL)
  · intro v
    exact ((mfderiv I I (f^[n]) x).le_opNorm v.val).trans
      (mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _))
  · intro v
    have hh := ((mfderiv I I (f.symm^[n]) (f^[n] x)).le_opNorm
      (mfderiv I I (f^[n]) x v.val)).trans
      (mul_le_mul_of_nonneg_right (h₂ _) (norm_nonneg _))
    have he : f.symm^[n] ∘ f^[n] = id := funext (power f n).left_inv
    have heq : ‖mfderiv I I (f.symm^[n] ∘ f^[n]) x v.val‖ =
        ‖mfderiv I I (f.symm^[n]) (f^[n] x) (mfderiv I I (f^[n]) x v.val)‖ := by
      rw [mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hi n _)
        (BlockCharts.mdiff_iterate I hf n _)]
    rw [he,mfderiv_id] at heq
    rw [← heq] at hh
    change ‖v.val‖ ≤ L * ‖(restriction hf hi n x v).val‖
    rw [restriction_apply]
    exact hh

variable [Nonempty M]

omit [Nonempty M] in
theorem le_Ks (n : ℕ) (x : M) :
    FiberCocycle.condition (restriction hf hi n x) ≤ Ks hf hi n :=
  le_ciSup (bounded hc hd n) x

theorem Ks_zero_or_one (n : ℕ) : Ks hf hi n = 0 ∨ 1 ≤ Ks hf hi n := by
  by_cases h : ∃ x, 1 ≤ FiberCocycle.condition (restriction hf hi n x)
  · obtain ⟨x,hx⟩ := h
    exact Or.inr (hx.trans (le_Ks hc hd n x))
  · left
    push Not at h
    have he : ∀ x, FiberCocycle.condition (restriction hf hi n x) = 0 :=
      fun x => (cond_zero_or_one _).resolve_right (h x).not_ge
    simp [Ks,he]

theorem Ks_nonneg (n : ℕ) : 0 ≤ Ks hf hi n := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (cond_nonneg _).trans (le_Ks hc hd n x)

theorem log_Ks_nonneg (n : ℕ) : 0 ≤ log (Ks hf hi n) := by
  rcases Ks_zero_or_one hc hd (hf := hf) (hi := hi) n with h|h
  · rw [h,log_zero]
  · exact log_nonneg h

theorem Ks_submul (m n : ℕ) :
    Ks hf hi (m+n) ≤ Ks hf hi m * Ks hf hi n :=
  ciSup_le fun x => (condition_add hf hi m n x).trans
    (mul_le_mul (le_Ks hc hd m _) (le_Ks hc hd n _) (cond_nonneg _) (Ks_nonneg hc hd m))

theorem log_Ks_subadditive : Subadditive (fun n => log (Ks hf hi n)) := by
  intro m n
  change log (Ks hf hi (m+n)) ≤ log (Ks hf hi m) + log (Ks hf hi n)
  rcases (Ks_nonneg hc hd (hf := hf) (hi := hi) (m+n)).eq_or_lt with h|h
  · rw [← h,log_zero]
    exact add_nonneg (log_Ks_nonneg hc hd m) (log_Ks_nonneg hc hd n)
  · have hu := Ks_submul hc hd (hf := hf) (hi := hi) m n
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (h.trans_le hu).ne'
    exact (log_le_log h hu).trans_eq (log_mul h₁ h₂)

/-- The limit exists without continuity or a constant rank hypothesis
on the family of stable spaces. -/
theorem limit_exists (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => log (Ks hf hi n) / n) atTop (𝓝 a) := by
  have h := log_Ks_subadditive hc hd (hf := hf) (hi := hi)
  refine ⟨h.lim,h.tendsto_lim ⟨0,?_⟩⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (log_Ks_nonneg hc hd n) (Nat.cast_nonneg _)

/-- Equation (1.1) for any positive power is equivalent to equation
(1.1) for the original diffeomorphism. -/
theorem equation11_iff_power {N : ℕ} (hN : 0 < N) : Equation11 hf hi ↔
    Equation11 (f := power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) := by
  refine ⟨fun h => h.power hc hN,fun h => ?_⟩
  obtain ⟨a,ha⟩ := limit_exists hc hd hf hi
  have ht : Tendsto (fun n => N*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
  have he : Tendsto (fun n : ℕ => log (Ks hf hi (N*n)) / n) atTop (𝓝 (N*a)) := by
    apply ((ha.comp ht).const_mul (N : ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,Nat.cast_mul]
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  unfold Equation11 at h ⊢
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  simp only [Ks_power_of_bound hf hi hK hb hN] at h
  have hz := (mul_eq_zero.mp (tendsto_nhds_unique he h)).resolve_left
    (Nat.cast_pos.mpr hN).ne'
  rwa [hz] at ha

end OneSided.stableSpace
