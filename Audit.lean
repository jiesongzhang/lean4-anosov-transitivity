module

import OneSided
import Lean

/- The type check explicitly unfolds the open-set definition of transitivity. -/
open OneSided

example {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {f : M ≃ₜ M} (C : Cocycle (⇑f) E) (b : DetectsPositiveGaps f C.logDist) (a : GeometricInputs C)
    (h : C.leastPeriodModuli) :
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V :=
  transitive_iff.mp (transitive_of_detection C b a h)

#check OneSided.mixing_of_zero_rate
#check OneSided.mixing_of_measured_graphs
#check OneSided.LiftedProduct.polynomial_of_eq11
#check OneSided.abelian_model_of_eq11
#print axioms OneSided.mixing_of_zero_rate
#print axioms OneSided.mixing_of_intrinsic_zero_rate
#print axioms OneSided.mixing_of_measured_graphs
#print axioms OneSided.transport_eq_of_agree
#print axioms OneSided.LiftedProduct.polynomial_of_eq11
#print axioms OneSided.model_average_cutoff
#print axioms OneSided.translation_bound_of_local
#print axioms OneSided.model_modulus_of_eq11
#print axioms OneSided.abelian_model_of_eq11
#check OneSided.transitive_of_measured_graphs
#print axioms OneSided.measuredSlides_iff_transitive_power
#print axioms OneSided.PathAtlas.full_radii
#print axioms OneSided.transitive_of_measured_graphs
#print axioms OneSided.transitive_of_measured_charts
#print axioms OneSided.transitive_of_graphs
#print axioms OneSided.transitive_or_repeller_of_topologicalAnosov
#print axioms OneSided.OrbitLeaf.variation_eq_ambient
#print axioms OneSided.EnergyData.dist_le_of_charts
#check OneSided.hit_of_zero_rate
#print axioms OneSided.transitive_of_zero_rate
#print axioms OneSided.transitive_of_pointwise_zero
#print axioms OneSided.transitive_of_intrinsic_zero_rate
#check OneSided.open_sets_of_eq11
#check OneSided.mixing_of_intrinsic_eq11
#print axioms OneSided.mixing_of_intrinsic_eq11
#check OneSided.mixing_of_fiber_eq11
#print axioms OneSided.mixing_of_fiber_eq11
#print axioms OneSided.mixing_of_inverse_eq11
#print axioms OneSided.Cocycle.FrameChange.equation11_iff_of_condition
#print axioms OneSided.Cocycle.equation11_iff_multiples
#print axioms OneSided.Cocycle.equation11_of_polynomial
#check OneSided.transitive_of_splitting
#print axioms OneSided.transitive_of_splitting
#print axioms OneSided.Cocycle.equation11_of_globalHolder
#check OneSided.transitive_of_detection
#check OneSided.transitive_of_periodic_approximation
#print axioms OneSided.transitive_of_detection
#print axioms OneSided.mixing_of_detection
#print axioms OneSided.transitive_of_periodic_approximation
#check OneSided.transitive_of_coneBlocks
#print axioms OneSided.transitive_of_coneBlocks
#check OneSided.no_repeller
#print axioms OneSided.transitive_of_periodic_moduli
#print axioms OneSided.mixing_of_periodic_moduli

#check OneSided.BlockCharts.original_product
#check OneSided.BlockCharts.mixing_of_adapted
#check OneSided.BlockCharts.linear_closing
#print axioms OneSided.BlockCharts.original_product
#print axioms OneSided.BlockCharts.mixing_of_adapted
#print axioms OneSided.BlockCharts.linear_closing
#print axioms OneSided.BlockCharts.zeroRate_of_periodic
#print axioms OneSided.BlockCharts.mixing_of_invariant_measure
#print axioms OneSided.FiberCocycle.restricted_equation11_iff

open Lean Elab Command

private meta def localName (env : Environment) (n : Name) : Bool :=
  if let some idx := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[idx.toNat]!
    (`OneSided).isPrefixOf m || m == `SmoothDynamics.JacobianDistortion ||
    m == `SmoothDynamics.StableGraph || m == `SmoothDynamics.BallVolume
  else false


/- Lean's own axiom collector for all project declarations in the
exported environment. Raw proof dependencies, including private bodies,
are checked by the separate dependency and kernel passes. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (n,info) in env.constants do
    unless localName env n do continue
    if info.isTheorem then thms := thms + 1
    if info.isUnsafe then throwError "Unsafe declaration {n}"
    if info.isPartial then
      if info.isTheorem || !n.toString.endsWith "._unsafe_rec" then
        throwError "Unexpected partial declaration {n}"
      continue
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    count := count + 1
  if thms == 0 then throwError "Empty theorem audit"
  logInfo m!"Axiom audit passed for {count} declarations ({thms} theorems, including generated ones)."

#print axioms OneSided.AnosovSplitting.holderProjection_of_frames
#print axioms OneSided.CenteredFamily.consequences_of_liminf
#print axioms OneSided.AnosovSplitting.paper_classification
#print axioms OneSided.AnosovSplitting.classification_criterion
#print axioms OneSided.CenteredFamily.direct_classification
#print axioms OneSided.CenteredFamily.analytic_conclusions
#print axioms OneSided.CenteredFamily.based_classification
#print axioms OneSided.CenteredFamily.theoremA_of_liminf
#print axioms OneSided.TorusClassification.intertwines
#print axioms OneSided.TorusClassification.degree
#print axioms OneSided.AnosovSplitting.theoremA
#print axioms OneSided.AnosovSplitting.reduction
#print axioms OneSided.AnosovSplitting.theoremA_explicit
#print axioms OneSided.AnosovSplitting.theoremA_unstable
#print axioms OneSided.AnosovSplitting.theoremA_of_liminf
#print axioms OneSided.AnosovSplitting.transport_and_product
#print axioms OneSided.Jordan.cat_example
#print axioms OneSided.manifoldTheorem
