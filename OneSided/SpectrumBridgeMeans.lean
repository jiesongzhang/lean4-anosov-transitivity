module

public import OneSided.SpectrumBridgeSteps

/-!
# An integrated translation estimate for actual averages

A finite measure on the original leaf charges oscillations there. It
need not have a density. Tonelli applied to the incidence relation of
balls proves integrability as well as the uniform counting estimate.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace OneSided.SpectrumBridge

variable {W S : Type*} [MetricSpace W] [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
  [Group S] [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
  [IsIsometricSMul S S] [MeasurableMul S]

/-- Average on the original leaf, evaluated at a point of the model. -/
noncomputable def avg (P : W ≃ₜ S) (ν : Measure W) (ρ : ℝ) (ψ : W → ℝ) (v : S) :=
  ⨍ x in ball (P.symm v) ρ, ψ x ∂ν

omit [Group S] [ProperSpace S] [IsIsometricSMul S S] [MeasurableMul S] in
private theorem incidence (P : W ≃ₜ S) (b : ℝ) :
    MeasurableSet {z : S × W | dist z.2 (P.symm z.1) < b} :=
  measurableSet_lt (measurable_snd.dist (P.symm.measurable.comp measurable_fst)) measurable_const

omit [Group S] [ProperSpace S] [IsIsometricSMul S S] [MeasurableMul S] in
theorem measurable_avg (P : W ≃ₜ S) (ν : Measure W) [SFinite ν] (ρ : ℝ)
    {ψ : W → ℝ} (hψ : Measurable ψ) : Measurable (avg P ν ρ ψ) := by
  let E := {z : S × W | dist z.2 (P.symm z.1) < ρ}
  have hm : MeasurableSet E := incidence P ρ
  have hb : Measurable (fun v => ν (ball (P.symm v) ρ)) :=
    measurable_measure_prodMk_left hm
  have hi : Measurable (fun v => ∫ x in ball (P.symm v) ρ, ψ x ∂ν) := by
    have hd := ((hψ.comp measurable_snd).indicator hm).stronglyMeasurable
    have hi' := (hd.integral_prod_right' (ν := ν)).measurable
    simp_rw [← integral_indicator measurableSet_ball]
    exact hi'
  unfold avg
  simp_rw [setAverage_eq,smul_eq_mul,measureReal_def]
  exact hb.ennreal_toReal.inv.mul hi

/-- It suffices to control distances at each fixed scale. -/
def Coarse {X Y : Type*} [MetricSpace X] [MetricSpace Y] (P : X → Y) : Prop :=
  ∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x y, dist x y ≤ b → dist (P x) (P y) < R

variable (P : W ≃ₜ S) (μ : Measure S) [μ.IsHaarMeasure]

omit [ProperSpace S] [BorelSpace S] in
theorem ball_mass (v : S) (R : ℝ) : μ (ball v R) = μ (ball 1 R) := by
  have he : (fun x => v * x) ⁻¹' ball v R = ball 1 R := by
    ext x
    have h := dist_mul_left v x 1
    rw [mul_one] at h
    simp only [mem_preimage,mem_ball,h]
  exact (measure_preimage_mul μ v _).symm.trans (congrArg μ he)

/-- The integral over centers of a local mass is bounded by the
total mass times the Haar volume of one fixed ball. -/
theorem count (m : Measure W) [IsFiniteMeasure m] {b R : ℝ}
    (hc : ∀ x y, dist x y ≤ b → dist (P x) (P y) < R) :
    Integrable (fun v => m.real (ball (P.symm v) b)) μ ∧
    (∫ v, m.real (ball (P.symm v) b) ∂μ) ≤ μ.real (ball 1 R) * m.real univ := by
  let E := {z : S × W | dist z.2 (P.symm z.1) < b}
  have hE : MeasurableSet E := incidence P b
  have hm : Measurable (fun v => m (ball (P.symm v) b)) :=
    measurable_measure_prodMk_left hE
  have he : (∫⁻ v, m (ball (P.symm v) b) ∂μ) = μ.prod m E :=
    (Measure.prod_apply hE).symm
  have hcount : (∫⁻ v, m (ball (P.symm v) b) ∂μ) ≤ μ (ball 1 R) * m univ := by
    rw [he,Measure.prod_apply_symm hE,← lintegral_const]
    apply lintegral_mono
    intro x
    refine le_trans ?_ (ball_mass μ (P x) R).le
    apply measure_mono
    intro v hv
    have hv' : dist x (P.symm v) < b := hv
    have h := hc _ _ hv'.le
    rwa [P.apply_symm_apply,dist_comm,← mem_ball] at h
  have hf := ENNReal.mul_ne_top (measure_ball_ne_top (μ := μ) (x := 1) (r := R))
    (measure_ne_top m univ)
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable (ne_top_of_le_ne_top hf hcount), ?_⟩
  unfold Measure.real
  rw [integral_toReal hm.aemeasurable (.of_forall fun _ => measure_lt_top _ _),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hf hcount

variable {ν : Measure W} [SFinite ν] {ρ A D Λ : ℝ} {d : ℕ}

/-- The bound at a fixed translation radius is uniform for *all*
functions satisfying the same weak mean inequality. -/
theorem bounded_translation (seg : HasSegments W) (hP : Coarse P) (hQ : Coarse P.symm)
    (hd : 1 ≤ d) (hρ : 0 < ρ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : W → ℝ) (m : Measure W) [IsFiniteMeasure m],
      Measurable ψ → LocalPoincare ψ ν m d A D Λ ρ →
      ∀ u : S, dist 1 u ≤ R →
      Integrable (fun v => |avg P ν ρ ψ (v * u) - avg P ν ρ ψ v| ^ d) μ ∧
      (∫ v, |avg P ν ρ ψ (v * u) - avg P ν ρ ψ v| ^ d ∂μ) ≤ C * m.real univ := by
  obtain ⟨B,_,hB⟩ := hQ R
  obtain ⟨N,hN⟩ := exists_nat_gt (B/ρ)
  let b := B + (1 + 2 * Λ) * ρ
  obtain ⟨r,_,hr⟩ := hP b
  let F := ((N : ℝ) * (2 * (D^2 * A)))^d
  refine ⟨max 1 (F * μ.real (ball 1 r)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro ψ m _ hψ h u hu
  let g := fun v => |avg P ν ρ ψ (v * u) - avg P ν ρ ψ v| ^ d
  have hF : 0 ≤ F := by unfold F; have := h.constant; positivity
  have hU := measurable_avg P ν ρ hψ
  have hg : Measurable g := by
    unfold g
    simp_rw [← Real.norm_eq_abs]
    exact ((hU.comp (measurable_mul_const u)).sub hU).norm.pow_const _
  have hb (v : S) : g v ≤ F * m.real (ball (P.symm v) b) := by
    have hv : dist (v * u) v = dist 1 u := by
      rw [dist_comm]
      simpa only [mul_one] using dist_mul_left v 1 u
    exact h.bounded_shift seg hd ((div_lt_iff₀ hρ).mp hN).le (hB _ _ (hv.trans_le hu)).le
  obtain ⟨hi,hc⟩ := count P μ m hr
  have hgi : Integrable g μ := (hi.const_mul F).mono' hg.aestronglyMeasurable
    (.of_forall fun v => by
      rw [Real.norm_of_nonneg (show 0 ≤ g v by unfold g; positivity)]
      exact hb v)
  refine ⟨hgi,(integral_mono hgi (hi.const_mul F) hb).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hc hF).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg

/-- Lemma 8.1 in powered integral form, with no integrability,
subdivision or local difference estimates among the inputs. -/
theorem translation [μ.IsMulRightInvariant] (seg : HasSegments W) (model : HasSegments S)
    (hP : Coarse P) (hQ : Coarse P.symm) (hd : 1 ≤ d) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : W → ℝ) (m : Measure W) [IsFiniteMeasure m],
      Measurable ψ → LocalPoincare ψ ν m d A D Λ ρ →
      ∀ u : S, Integrable (fun v => |avg P ν ρ ψ (v * u) - avg P ν ρ ψ v| ^ d) μ ∧
      (∫ v, |avg P ν ρ ψ (v * u) - avg P ν ρ ψ v| ^ d ∂μ) ≤
        C * (1 + dist 1 u)^d * m.real univ := by
  have ht := bounded_translation (ν := ν) (A := A) (D := D) (Λ := Λ) P μ seg hP hQ hd hρ
  obtain ⟨C,hC,hunit⟩ := ht 1
  refine ⟨C,hC,?_⟩
  intro ψ m _ hψ h u
  have hi (w : S) : Integrable (fun v => |avg P ν ρ ψ (v * w) - avg P ν ρ ψ v| ^ d) μ := by
    obtain ⟨_,_,hb⟩ := ht (dist 1 w)
    exact (hb ψ m hψ h w le_rfl).1
  obtain ⟨n,c,h₀,h₁,hs,hn⟩ := model.unit_steps 1 u
  refine ⟨hi u, (translation_bound_of_unit μ _ hd
    (mul_nonneg hC.le measureReal_nonneg) hi (fun w hw => (hunit ψ m hψ h w hw).2)
    u c h₀ h₁ hs hn).trans_eq ?_⟩
  ring

end OneSided.SpectrumBridge
