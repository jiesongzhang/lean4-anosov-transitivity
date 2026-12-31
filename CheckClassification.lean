import OneSided.StatementA
import OneSided.PaperClassification
import OneSided.DirectClassification
import OneSided.ProductCoverCriterion

/- External tests. Expand the derivative formula, both open sets,
the covering of M and the time-one conjugacy equation. -/
open OneSided Manifold Bundle Function Filter Topology

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

variable [CompactSpace M] [ConnectedSpace M] [Nontrivial M] [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (localCharts : HasLocalCharts I f S U)
    (rate : Tendsto (fun n : ℕ => Real.log (⨆ x, FiberCocycle.condition
      (stableSpace.restriction (hf.mdifferentiable (by norm_num))
        (hi.mdifferentiable (by norm_num)) n x)) / (n : ℝ)) atTop (𝓝 0))

include A hf hi localCharts rate

example (growth : GrowthTheorem) (discrete : DiscreteRepresentationTheorem) :
    (∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ k : ℕ, ∀ n ≥ k, ∃ x ∈ U, f^[n] x ∈ V) ∧
    ∃ (Δ : Type) (_ : Group Δ) (r : ℝ)
      (D : TorusClassification f (Module.finrank ℝ W) Δ r),
      0 < r ∧ r < 1 ∧ Finite Δ ∧ IsCoveringMap D.project ∧ Surjective D.project ∧
      (∀ x : M, Nat.card {t // D.project t = x} = Nat.card Δ) ∧
      (∀ t, D.project (D.automorphism t) = f (D.project t)) ∧
      (∀ v, IntegerPoint (D.lift v) ↔ IntegerPoint v) ∧
      (∀ z, RealEigenvalue D.lift.toLinearEquiv.toLinearMap z → ‖z‖ = r ∨ 1 < ‖z‖) ∧
      (∀ g t, D.action g t = t → g = 1) ∧
      (∀ x, D.conj (f x) = D.model (D.conj x)) := by
  obtain ⟨mix,Δ,_,r,hr,hr',⟨D⟩⟩ :=
    A.paper_classification hf hi localCharts rate growth discrete
  refine ⟨fun U V hu hU hv hV => eventually_atTop.mp (mix U V hu hU hv hV),
    Δ,inferInstance,r,D,hr,hr',D.finite,D.isCovering,D.surjective,D.degree,
    D.intertwines,D.integral,?_,D.free,D.conjugacy⟩
  intro z hz
  exact (lt_or_gt_of_ne (D.hyperbolic z hz)).imp (D.stable z hz) id

/- No Gromov or Malcev hypotheses for this implication. -/
example (x : M) (B : Subgroup (FundamentalGroup M x)) [B.FiniteIndex]
    [IsMulCommutative B] :
    ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  (A.classification_criterion hf hi localCharts rate x).2.2.mpr
    ⟨B,inferInstance,inferInstance⟩

#check AnosovSplitting.paper_classification
#check AnosovSplitting.classification_criterion
#print OneSided.HasLocalCharts
#print OneSided.GrowthTheorem
#print OneSided.DiscreteRepresentationTheorem
#print axioms AnosovSplitting.paper_classification
#print axioms AnosovSplitting.classification_criterion
#print axioms CenteredFamily.direct_classification
#print axioms CenteredFamily.based_classification
#print axioms AnosovSplitting.fundamental_growth
#print axioms TorusClassification.fundamental
#print axioms MalcevLattice.dynamic_realization
#print axioms DiscreteRepresentationTheorem.completion

#check OneSided.AnosovSplitting.theoremA_of_inputs
#check OneSided.AnosovSplitting.reduction
#print axioms OneSided.AnosovSplitting.theoremA_of_inputs
#print axioms OneSided.AnosovSplitting.reduction
