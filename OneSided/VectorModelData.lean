module

public import OneSided.VectorModelGeometry
public import OneSided.VectorModelChart
public import Mathlib.Algebra.Group.TransferInstance

/-!
# All stable subgroup data from a single ambient exponential chart

The contracted subgroup is realized on a small carrier by transporting
multiplication along its Euclidean parametrization. Its intrinsic distance,
its Haar measure and its logarithmic spectrum are then constructed. This
keeps the universe of the ambient group arbitrary.
-/

@[expose] public section
noncomputable section

namespace OneSided.ExponentialChart
open Function Module MeasureTheory SpectrumBridge Topology

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]
    (E : ExponentialChart G L) (F : G ≃ₜ* G)

private theorem transfer {S : Type} [TopologicalSpace S] (e : S ≃ₜ contractedGroup F) :
    ∃ _ : Group S, Nonempty (ModelStable F S) := by
  let I := ModelStable.canonical F
  let _ : Group S := e.toEquiv.group
  let b : S ≃* contractedGroup F := e.toEquiv.mulEquiv
  let i : S →* G := I.incl.comp b.toMonoidHom
  have hi : IsEmbedding i := I.embedding.comp e.isEmbedding
  refine ⟨inferInstance, ⟨i, hi, ?_⟩⟩
  intro x
  rw [← I.stable]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨b v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨b.symm v, congrArg I.incl (b.apply_symm_apply v)⟩

include E in
theorem small_stable :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S), Nonempty (ModelStable F S) := by
  obtain ⟨g, h⟩ := transfer F (E.stableSlice (ModelStable.canonical F)).Exp
  exact ⟨_, g, inferInstance, h⟩

variable [LieModule.IsNilpotent L L]

/-- The metric and all spectral data come from the ambient group law.
In particular there is no assumed agreement of two independent logarithms. -/
theorem stable_geometry :
    ∃ (S : Type) (_ : Group S) (_ : MetricSpace S) (_ : MeasurableSpace S)
      (I : ModelStable F S) (T : S ≃* S) (μ : Measure S)
      (σ : Fin (finrank ℝ (E.contracted F)) → ℂ) (J : LogChart T μ σ)
      (b : (Fin (finrank ℝ (E.contracted F)) → ℝ) →ₗ[ℝ] L),
      IsTopologicalGroup S ∧ IsIsometricSMul S S ∧ ProperSpace S ∧ HasSegments S ∧
      BorelSpace S ∧ μ.IsHaarMeasure ∧ Semiconj I.incl T F ∧
      ∀ v, E.log (I.incl (J.Exp v)) = b v := by
  obtain ⟨S, gS, tS, ⟨I⟩⟩ := E.small_stable F
  have ht : IsTopologicalGroup S := I.embedding.isInducing.isTopologicalGroup I.incl
  let P := (E.stableSlice I).groupChart
  let _ := P.metric
  let _ : MeasurableSpace S := borel S
  have hb : BorelSpace S := ⟨rfl⟩
  obtain ⟨T, μ, σ, J, b, hT, hμ, he⟩ := E.stable_chart I
  exact ⟨S, gS, P.metric, borel S, I, T, μ, σ, J, b, ht, P.left_invariant,
    P.proper, P.segments, hb, hμ, hT, he⟩

end OneSided.ExponentialChart
