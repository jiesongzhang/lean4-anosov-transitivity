module

public import OneSided.Main
public import Mathlib.Dynamics.Ergodic.Function
public import PaperLib.Probability.Ergodic.ErgodicDecomposition
public import PaperLib.Probability.Ergodic.KingmanSubadditive

/-!
# Identification of distortion rates on ergodic components

PaperLib supplies Kingman's theorem and the decomposition into ergodic measures.
The limit furnished by Kingman's theorem is invariant, hence constant almost
everywhere on each typical component. Conditional expectation identifies the
constant with the limit at the original point. Only periodic approximation
remains as a hypothesis in the ergodic part of the argument.
-/

@[expose] public section

namespace OneSided

open Function Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

/-- For almost every point, the asymptotic rate of a nonnegative integrable
subadditive process agrees with the rate almost everywhere on an ergodic component. -/
theorem subadditive_components {M : Type} [MeasurableSpace M] [StandardBorelSpace M]
    {g : M → M} (μ : ProbabilityMeasure M) (hμ : MeasurePreserving g μ μ)
    (u : ℕ → M → ℝ) (hint : ∀ n, Integrable (u n) (μ : Measure M))
    (hpos : ∀ n x, 0 ≤ u n x)
    (hsub : ∀ m n x, u (m + n) x ≤ u m x + u n (g^[m] x)) :
    ∀ᵐ x ∂(μ : Measure M), ∃ (ν : ProbabilityMeasure M) (a : ℝ),
      Ergodic g ν ∧ HasGap u x a ∧ ∀ᵐ y ∂(ν : Measure M), HasGap u y a := by
  let ρ := (μ : Measure M)
  let κ := ergodicComponentKernel ρ g
  let a := subadditiveLimit g u ρ
  have hF : IsSubadditiveCocycle g u ρ :=
    ⟨fun {_} _ => hint _, fun {m n} _ _ => Eventually.of_forall (hsub m n)⟩
  have hb : BddBelow ((fun n : ℕ => (∫ x, u n x ∂ρ) / (n : ℝ)) '' Set.Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (integral_nonneg (hpos n)) (Nat.cast_nonneg _)
  have hlim : ∀ᵐ x ∂ρ, HasGap u x (a x) := ae_tendsto_subadditiveLimit hμ hF hb
  have hlim' : ∀ᵐ x ∂(κ ∘ₘ ρ), HasGap u x (a x) := by
    rw [show κ ∘ₘ ρ = ρ from ergodicComponentKernel_comp_self ρ g]
    exact hlim
  have ha : Measurable[MeasurableSpace.invariants g] a :=
    measurable_invariants_subadditiveLimit g u ρ
  have ha' : Measurable a := ha.mono (MeasurableSpace.invariants_le g) le_rfl
  have hai : Integrable a ρ := integrable_subadditiveLimit hμ hF hb
  have hcond := condExp_invariants_ae_eq_integral_ergodicComponentKernel g hai
  rw [condExp_of_stronglyMeasurable (MeasurableSpace.invariants_le g)
    ha.stronglyMeasurable hai] at hcond
  filter_upwards [hlim, Measure.ae_ae_of_ae_comp hlim',
    ae_ergodic_ergodicComponentKernel hμ, hcond] with x hx hν he hval
  refine ⟨ergodicComponentProbMeasure ρ g x, a x, ?_⟩
  rw [coe_ergodicComponentProbMeasure]
  refine ⟨he, hx, ?_⟩
  have inv : a ∘ g =ᵐ[κ x] a := EventuallyEq.of_eq (subadditiveLimit_comp g u ρ)
  obtain ⟨c, hc⟩ := he.ae_eq_const_of_ae_eq_comp₀ ha'.nullMeasurable inv
  have hc' : a x = c := by
    change a x = ∫ y, a y ∂κ x at hval
    rw [hval, integral_congr_ae hc]
    change (∫ _ : M, c ∂κ x) = c
    simp
  filter_upwards [hν, hc] with y hy hyc
  change a y = c at hyc
  rwa [hc', ← hyc]

namespace Cocycle

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M} (C : Cocycle g E)

/-- Approximation of an ergodic distortion rate by a periodic return rate. -/
def PeriodicApproximation : Prop :=
  letI := borel M
  ∀ ν : ProbabilityMeasure M, Ergodic g ν → ∀ a : ℝ,
    (∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a) →
    ∀ ε : ℝ, 0 < ε → ∃ (p : M) (k : ℕ) (b : ℝ),
      0 < k ∧ IsPeriodicPt g k p ∧ HasReturnGap C.logDist p k b ∧ |a - b| < ε

variable [Nontrivial E] [CompactSpace M]

/-- The component hypothesis of `GapInputs` follows for every cocycle in the
compact metric setting from the continuity and subadditivity of its log distortion. -/
theorem gap_components :
    letI := borel M
    ∀ μ : ProbabilityMeasure M, MeasurePreserving g μ μ →
      ∀ᵐ x ∂(μ : Measure M), ∃ (ν : ProbabilityMeasure M) (a : ℝ),
        Ergodic g ν ∧ HasGap C.logDist x a ∧ ∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro μ hμ
  refine subadditive_components μ hμ C.logDist ?_
    (fun _ _ => Real.log_nonneg (distortion_ge_one _)) C.subadd
  intro n
  have hc : Continuous (C.logDist n) :=
    (C.regular n).log (fun _ => (zero_lt_one.trans_le (distortion_ge_one _)).ne')
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Assemble the inputs for the periodic-to-uniform argument. -/
theorem gapInputs_of_approximation (h : C.PeriodicApproximation) : C.GapInputs :=
  ⟨C.gap_components, h⟩

end Cocycle

variable {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {f : M ≃ₜ M} (C : Cocycle (⇑f) E)

/-- Mixing from periodic approximation, leaf geometry, and one spectral modulus
for each least-period return. Ergodic decomposition is proved in the imported library. -/
theorem mixing_of_periodic_approximation (approx : C.PeriodicApproximation)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Mixing f :=
  mixing_of_periodic_moduli C (C.gapInputs_of_approximation approx) geometry periodic

/-- Transitivity with only periodic approximation left in the ergodic input. -/
theorem transitive_of_periodic_approximation (approx : C.PeriodicApproximation)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Transitive f :=
  (mixing_of_periodic_approximation C approx geometry periodic).transitive

end OneSided
