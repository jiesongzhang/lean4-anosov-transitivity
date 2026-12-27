module

public import OneSided.GlobalHolder
public import OneSided.Splitting
public import OneSided.ShadowCone

/-!
# An optional periodic criterion for equation (1.1)

The input to this route is the two-sided multiplicative ergodic theorem
in measurable projection form for the conjugation action, together with
Hölder comparisons and exponential closing. Only a strictly positive gap
needs to be transferred to a periodic point. There is no approximation
hypothesis on the Lyapunov exponents and no assumed cone block.
-/

@[expose] public section
open MeasureTheory Function Filter
open scoped Topology
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {f : M ≃ₜ M} (C : Cocycle (⇑f) E) {γ ε τ : ℝ}

namespace Cocycle

variable [Nonempty M]

/-- The finite measurable splitting and the two vector limits are inputs.
No uniformity in the base point or in the vector is required. -/
def HasSplittings (m : C.MeasurableSteps) : Prop :=
  letI := borel M
  letI : BorelSpace M := ⟨rfl⟩
  ∀ ν : ProbabilityMeasure M, Ergodic f ν →
    Nonempty (MeasurableSplitting (C.conjugation m) (ν : Measure M))

theorem detection_of_splitting (m : C.MeasurableSteps) (splits : C.HasSplittings m)
    (H : C.HolderFrames) (hτ : 0 ≤ τ) (hτ' : τ < 1) (closing : ExponentialClosing f τ) :
    DetectsPositiveGaps f C.logDist := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro ν hν a ha hy
  obtain ⟨S⟩ := splits ν hν
  have htop : ∀ᵐ x ∂(ν : Measure M),
      Tendsto (fun n : ℕ => Real.log ‖travel f (C.conjugation m).F n x‖ / n) atTop (𝓝 a) := by
    simpa only [C.conjugation_log, HasGap] using hy
  obtain ⟨R⟩ := S.toRateSplit hν.toMeasurePreserving ha htop
  obtain ⟨p,n,hn,hp,hc⟩ :=
    R.periodic_witness H (C.conjugation_apply m) hν.toMeasurePreserving hτ hτ' closing
  exact ⟨p,n,_,hn,hp,C.return_formula p n hp,C.ExpandingCone_positive hn hp hc.expandingCone⟩

/-- A sufficient condition for (1.1), using only the least-period data
and the orbit, regularity and splitting hypotheses. -/
theorem equation11_of_splitting (m : C.MeasurableSteps) (splits : C.HasSplittings m)
    (H : C.HolderFrames) (cores : ContractingCores f γ ε τ) (shadow : CyclicShadowing f)
    (periodic : C.leastPeriodModuli) : C.Equation11 :=
  C.equation11_iff.mpr (C.subexp_of_detection
    (C.detection_of_splitting m splits H cores.τ_nonneg cores.τ_lt
      (cores.exponential_closing shadow)) periodic)

theorem equation11_of_globalHolder (h : C.GlobalHolder)
    (splits : C.HasSplittings h.measurableSteps)
    (cores : ContractingCores f γ ε τ) (shadow : CyclicShadowing f)
    (periodic : C.leastPeriodModuli) : C.Equation11 :=
  C.equation11_of_splitting h.measurableSteps splits h.frames cores shadow periodic

end Cocycle

variable [ConnectedSpace M]

theorem mixing_of_splitting (m : C.MeasurableSteps) (splits : C.HasSplittings m)
    (H : C.HolderFrames) (cores : ContractingCores f γ ε τ) (shadow : CyclicShadowing f)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Mixing f :=
  mixing_of_eq11 C geometry (C.equation11_of_splitting m splits H cores shadow periodic)

theorem transitive_of_splitting (m : C.MeasurableSteps) (splits : C.HasSplittings m)
    (H : C.HolderFrames) (cores : ContractingCores f γ ε τ) (shadow : CyclicShadowing f)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Transitive f :=
  (mixing_of_splitting C m splits H cores shadow geometry periodic).transitive

end OneSided
