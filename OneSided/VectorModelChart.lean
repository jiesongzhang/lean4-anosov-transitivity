module

public import OneSided.VectorModelStable
public import OneSided.SpectrumBridgePowers

/-!
# The stable chart for the spectral comparison

Choose the characteristic polynomial of the restriction, counted with
multiplicities, and push additive Haar volume forward along its exponential.
The stable logarithm and the ambient logarithm agree via the real inclusion.
-/

@[expose] public section
noncomputable section

namespace OneSided.ExponentialChart
open Function Module MeasureTheory SpectrumBridge

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] (E : ExponentialChart G L)
    {S : Type*} [Group S] [MetricSpace S] {F : G ≃ₜ* G} (I : ModelStable F S)
    {T : S ≃* S} (hT : Semiconj I.incl T F)

include hT in
theorem stable_action :
    ∃ A : RealAction (finrank ℝ (E.contracted F)), Semiconj (E.stableSlice I).Exp A T := by
  let P := E.stableSlice I
  let B := (P.Exp.toEquiv.trans T.toEquiv).trans P.Exp.symm.toEquiv
  have hb (x) : P.j (B x) = E.linear F (P.j x) := by
    rw [← P.log_exp, ← P.log_exp, E.linear_log, ← hT]
    change E.log (I.incl (P.Exp (P.Exp.symm (T (P.Exp x))))) = _
    rw [Homeomorph.apply_symm_apply]
  let C : (Fin (finrank ℝ (E.contracted F)) → ℝ) ≃ₗ[ℝ] (Fin (finrank ℝ (E.contracted F)) → ℝ) :=
    { toEquiv := B
      map_add' := fun x y => P.injective (by
        change P.j (B (x+y)) = P.j (B x + B y)
        rw [hb, map_add P.j, map_add, map_add, hb, hb])
      map_smul' := fun c x => P.injective (by
        change P.j (B (c • x)) = P.j (c • B x)
        rw [hb, map_smul P.j, map_smul, map_smul, hb]) }
  exact ⟨C.toContinuousLinearEquiv, fun x => P.Exp.apply_symm_apply _⟩

variable [LieModule.IsNilpotent L L] [MeasurableSpace S] [BorelSpace S] [ContinuousMul S]

include hT in
theorem stable_chart_of_action :
    ∃ (μ : Measure S) (σ : Fin (finrank ℝ (E.contracted F)) → ℂ)
      (J : LogChart T μ σ) (b : (Fin (finrank ℝ (E.contracted F)) → ℝ) →ₗ[ℝ] L),
      μ.IsHaarMeasure ∧ ∀ v, E.log (I.incl (J.Exp v)) = b v := by
  let P := E.stableSlice I
  obtain ⟨A, hA⟩ := E.stable_action I hT
  obtain ⟨σ, hσ⟩ := A.roots_list
  let vol : Measure (Fin (finrank ℝ (E.contracted F)) → ℝ) := Measure.addHaar
  let J : LogChart T (vol.map P.Exp) σ :=
    { A := A
      roots := hσ
      Exp := P.Exp
      powers := P.powers
      linearizes := hA
      vol := vol
      volume := rfl }
  exact ⟨_, σ, J, P.j, P.haar vol, P.log_exp⟩

/-- Existence from the genuine stable subgroup. The list, Haar measure,
restricted action and coordinate inclusion are all outputs. -/
theorem stable_chart :
    ∃ (T : S ≃* S) (μ : Measure S) (σ : Fin (finrank ℝ (E.contracted F)) → ℂ)
      (J : LogChart T μ σ) (b : (Fin (finrank ℝ (E.contracted F)) → ℝ) →ₗ[ℝ] L),
      Semiconj I.incl T F ∧ μ.IsHaarMeasure ∧ ∀ v, E.log (I.incl (J.Exp v)) = b v := by
  obtain ⟨T, hT⟩ := I.exists_action
  obtain ⟨μ, σ, J, b, hμ, hb⟩ := E.stable_chart_of_action I hT
  exact ⟨T, μ, σ, J, b, hT, hμ, hb⟩

end OneSided.ExponentialChart
