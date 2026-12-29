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

private def localName (env : Environment) (n : Name) : Bool :=
  if let some idx := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[idx.toNat]!
    (`OneSided).isPrefixOf m || m == `SmoothDynamics.JacobianDistortion ||
    m == `SmoothDynamics.StableGraph || m == `SmoothDynamics.BallVolume
  else false

/- Traverse the declarations actually used in the proof of the entry point.
The imported environment includes the private proof bodies. -/
private partial def traverseLocal (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  unless localName env n do
    modify (·.insert n)
    return
  modify (·.insert n)
  if let some c := env.find? n then
    if let some v := c.value? (allowOpaque := true) then
      for m in v.getUsedConstants do traverseLocal env m

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut byMod : NameMap Nat := {}
  for (n, info) in env.constants do
    unless localName env n do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    byMod := byMod.insert mod (byMod.getD mod 0 + 1)
    if info.isTheorem then thms := thms + 1
    if info.isUnsafe then throwError "Unsafe declaration {n}"
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    count := count + 1
  for mod in [
      `BlockAtlas, `BlockCharts, `BlockDerivative, `BlockMixing, `BlockPeriodic,
      `BlockPowers, `BlockTransitivity, `ConeRates, `ConservativeMixing, `CrossCharts,
      `CrossClosing, `CrossDisks, `CrossExpansive, `CrossPerturbation, `CrossSequence,
      `CrossShadowing, `CyclicTracing, `InvariantSubspaces, `LinearClosing, `LocalFrames,
      `PowerDisks, `PowerRates, `TangentCone, `UniformBlocks,
      `AbelianModel, `DirectMixing, `MeasuredMixing, `ModelSpectrum, `ModelRigidity,
      `PathIndependence, `PolynomialProduct, `Adapted, `Adjoint, `AtlasTransitivity, `AtlasVolume, `Basin, `BlockSelection,
      `Boundary, `Bracket, `Canonical, `ChangeOfVariables, `Closing, `Cocycle,
      `Comparison, `Cone, `ConeAssembly, `Conjugation, `Continuation, `CoreArcs,
      `CoreDecay, `CoreTrap, `Detection, `Direct, `Distortion, `Dyadic,
      `Energy, `EnvelopeNorm, `Equation11, `Exclusion, `FiberProducts, `Fibers,
      `FixedScale, `FromSplitting, `Gelfand, `GeometricCore, `Geometry, `GlobalHolder,
      `GraphArc, `GraphBox, `Growth, `IntrinsicBoxes, `LateVisits, `LeafBalls,
      `LeafCore, `LeafDynamics, `LeafExtent, `LeafLength, `LeafRadial, `LeafVariation,
      `LeastPeriod, `Lifting, `LocalScale, `LocalVolume, `Main, `MeasuredCharts,
      `MetricChange, `MinimalSaturated, `OrbitDistance, `OrbitJoin, `OrbitLimits, `OrbitShift,
      `OrbitSubarc, `PaperLib, `Patch, `Periodic, `Plaques, `Pointwise,
      `Profiles, `Radial, `RateSplit, `RealPlaques, `RegularReturns, `Rescale,
      `Scope, `ShadowCone, `SomePartner, `Source, `Spectral, `Splitting,
      `StablePartners, `Subexponential, `Tempered, `TopologicalSource, `Tracks, `Transitivity,
      `Volume] do
    let m := `OneSided ++ mod
    unless byMod.contains m do throwError "Missing module {m}"
    logInfo m!"{m}  {byMod.getD m 0} declarations"
  for m in [`SmoothDynamics.JacobianDistortion, `SmoothDynamics.StableGraph, `SmoothDynamics.BallVolume] do
    unless byMod.contains m do throwError "Missing shared module {m}"
    logInfo m!"{m}  {byMod.getD m 0} declarations"
  logInfo m!"Axiom audit passed for {count} declarations ({thms} theorems, including generated ones)."
  let simple := ((traverseLocal env `OneSided.hit_of_zero_rate).run {}).2
  let simpleSteps := [`Cocycle.subexp_of_eq11, `no_repeller_of_eq11,
    `OrbitBrackets.transitive_or_repeller, `minimal_saturated, `OrbitBrackets.core_decay,
    `OrbitBrackets.core_trap, `lateSet.saturated, `OrbitBrackets.late_visits, `Repeller.edge,
    `BackwardVolume.forbidden, `EnergyData.dist_le, `Charts.diameter, `growth_bound,
    `Transport.complete, `Edge.exclude, `no_repeller, `of_iterate]
  for n in simpleSteps do
    unless simple.contains (`OneSided ++ n) do throwError "Missing from transitivity: {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `mixing_of_iterate, `mixing_of_eq11,
      `Mixing.transitive, `transitive_of_eq11, `Cocycle.subexp_of_detection] do
    if simple.contains (`OneSided ++ n) then throwError "Unexpected transitivity dependency: {n}"
  logInfo m!"Transitivity alone uses all {simpleSteps.length} tested steps, without the mixing proof."
  let mix := ((traverseLocal env `OneSided.mixing_of_measured_graphs).run {}).2
  for n in [`mixing_of_zero_rate, `OrbitBrackets.mixing_of_transitive,
      `OrbitBrackets.trace_endpoints, `Itinerary.eventually, `eventually_of_local_returns,
      `OrbitBrackets.transitive_or_repeller, `mixing_of_iterate, `no_repeller_of_eq11,
      `Transport.complete, `EnergyData.dist_le, `MeasuredCharts.toCharts] do
    unless mix.contains (`OneSided ++ n) do throwError "Missing direct mixing step {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `Spectral.visits, `mixing_of_eq11,
      `measuredSlides_iff_transitive_power, `no_repeller_of_transitive, `leafGeometry_of_transitive,
      `Cocycle.subexp_of_detection] do
    if mix.contains (`OneSided ++ n) then throwError "Unexpected direct mixing dependency {n}"
  logInfo "Direct mixing uses endpoint tracing and connectedness without cyclic source data."
  let poly := ((traverseLocal env `OneSided.LiftedProduct.polynomial_of_eq11).run {}).2
  for n in [`LiftedProduct.polynomial_global_product, `LiftedProduct.stable_projection,
      `LiftedProduct.unstable_projection, `polynomial_of_cross_bounds, `growth_bound,
      `LiftedProduct.smallTransport_of_profiles, `LiftedProduct.CoverCharts.diameter,
      `Cocycle.subexp_of_eq11, `EnergyData.dist_le] do
    unless poly.contains (`OneSided ++ n) do throwError "Missing polynomial product step {n}"
  for n in [`BackwardVolume.forbidden, `Charts.diameter, `no_repeller] do
    if poly.contains (`OneSided ++ n) then throwError "Unexpected basin dependency {n}"
  let model := ((traverseLocal env `OneSided.abelian_model_of_eq11).run {}).2
  for n in [`model_modulus_of_eq11, `model_spectrum_of_eq11, `ModelComparison.sum_le,
      `ModelComparison.translation_lower, `translated_cutoff_zero, `translation_rate_bound,
      `abelian_model_of_single_modulus, `derived_le_unstable_of_single_modulus,
      `bracket_mem_product_eigenspace, `log_commutator_mem_derived, `abelian_model_of_lattice,
      `lattice_commute_of_contraction, `span_mod_derived_of_compact_representatives,
      `abelian_of_commuting_mod_derived] do
    unless model.contains (`OneSided ++ n) do throwError "Missing algebraic model step {n}"
  logInfo "Polynomial product and model rigidity dependencies verified."
  let topo := ((traverseLocal env `OneSided.transitive_or_repeller_of_topologicalAnosov).run {}).2
  for n in [`minimal_saturated, `bracket_of_shadowing, `coreDecay_of_expansive, `lateSet.saturated_of_uniform,
      `SaturatedCore.late_visits, `UniformBrackets.core_trap, `SaturatedCore.transitive_or_repeller] do
    unless topo.contains (`OneSided ++ n) do throwError "Missing topo dependency {n}"
  for n in [`OrbitBrackets.core_decay, `OrbitBrackets.core_trap, `Spectral.mixing] do
    if topo.contains (`OneSided ++ n) then throwError "Unexpected topo dependency {n}"
  for n in [`Dynamics.IsTwoSidedExpansiveWith.exists_uniform_plaque_contraction,
      `Dynamics.HasTwoSidedShadowing.hasCanonicalCoordinates] do
    unless topo.contains n do throwError "Missing PaperLib dependency {n}"
    if simple.contains n then throwError "Unexpected PaperLib dependency {n}"
  logInfo "Topological dependencies correct."

  let graph := ((traverseLocal env `OneSided.transitive_of_graphs).run {}).2
  let graphSteps := [`transitive_of_zero_rate, `OrbitRates.ofGraphs, `coreArcs_of_local_graphs,
    `GraphBox.arc, `graph_arc, `OrbitRates.intersections, `bracket_of_shadowing, `PathAtlas.plaques,
    `OrbitLeaf.segments, `OrbitLeaf.compact_ball, `PathAtlas.bounded_lift, `reach_closed, `Reach.join]
  for n in graphSteps do
    unless graph.contains (`OneSided ++ n) do throwError "Missing graph step {n}"
  for n in [`SmoothDynamics.StableGraph.IsCrossContracting.exists_graph,
      `Dynamics.HasTwoSidedShadowing.hasCanonicalCoordinates] do
    unless graph.contains n do throwError "Missing graph dependency {n}"
  logInfo m!"Graph construction passes {graphSteps.length} local and two external dependency checks."
  let measured := ((traverseLocal env `OneSided.transitive_of_measured_graphs).run {}).2
  let measuredSteps := [`OrbitRates.ofGraphs, `graph_arc, `PathAtlas.partners,
    `PathAtlas.partners_clopen, `PathAtlas.exists_partner, `PathAtlas.small_partner,
    `transitive_or_repeller_of_topologicalAnosov, `FixedScale.topologicalAnosov,
    `FixedScale.canonical, `OrbitRates.near_diagonal, `OrbitRates.expansive, `MeasuredCharts.same,
    `MeasuredCharts.toCharts, `Cocycle.block_ceiling, `AtlasVolumeData.toBackwardVolume,
    `AtlasVolumeData.pullback_finite, `PathAtlas.iterate_dist_bound, `PathAtlas.boxes,
    `PathAtlas.radial_of_nontrivial, `PathAtlas.measurableSet_leafBall, `PathAtlas.plaques,
    `BackwardVolume.forbidden, `EnergyData.dist_le, `Transport.complete, `no_repeller_of_eq11]
  for n in measuredSteps do
    unless measured.contains (`OneSided ++ n) do throwError "Missing measured step {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `mixing_of_iterate, `mixing_of_eq11,
      `Mixing.transitive, `transitive_of_eq11, `Cocycle.subexp_of_detection] do
    if measured.contains (`OneSided ++ n) then throwError "Unexpected measured dependency {n}"
  for n in [`measuredSlides_iff_transitive_power, `leafGeometry_of_transitive, `no_repeller_of_transitive] do
    if measured.contains (`OneSided ++ n) then throwError "Unexpected scope dependency {n}"
  logInfo m!"Measured charts use all {measuredSteps.length} tested steps."
  let energy := ((traverseLocal env `OneSided.EnergyData.dist_le_of_charts).run {}).2
  for n in [`EnergyData.of_charts, `LocalPoincare.of_charts, `LeafVolumeCharts.doubling,
      `LeafVolumeCharts.lower, `LeafVolumeCharts.upper, `CutoffTransport.lip, `EnergyData.dist_le] do
    unless energy.contains (`OneSided ++ n) do throwError "Missing local volume step {n}"
  unless energy.contains `SmoothDynamics.BallVolume.chart_bound do throwError "Missing ball estimate"
  logInfo "Local volume and conditional energy dependencies verified."
  let direct := ((traverseLocal env `OneSided.transitive_of_eq11).run {}).2
  let directSteps := [`Cocycle.subexp_of_eq11, `Cocycle.envelope_eq_Ks, `Cocycle.attained,
    `Subexp.of_tendsto_zero, `Subexp.envelope, `Subexp.iterate, `no_repeller_of_eq11,
    `Repeller.edge, `BackwardVolume.forbidden, `EnergyData.dist_le, `Charts.diameter,
    `growth_bound, `Transport.complete, `Edge.exclude, `no_repeller,
    `Spectral.mixing, `mixing_of_iterate, `mixing_of_eq11]
  for n in directSteps do
    unless direct.contains (`OneSided ++ n) do throwError "Missing from (1.1) proof: {n}"
  logInfo m!"The direct proof uses all {directSteps.length} checked steps from (1.1) to transitivity."
  let used := ((traverseLocal env `OneSided.transitive_of_detection).run {}).2
  let steps := [`Cocycle.gap_components, `subadditive_components, `Cocycle.subexp_of_detection,
    `OrbitBrackets.uniform_lift, `OrbitBrackets.localProduct, `HasSegments.radial,
    `HasSegments.radial_closure, `Radial.gap, `gap_map, `first_distance,
    `Charts.PatchData.chain, `Charts.PatchData.germ,
    `Charts.Distortion.LiftData.probe, `centered_upper, `capped_lift,
    `Charts.Distortion.DiskData.segment, `Charts.Distortion.DiskData.chord, `Transport.segments,
    `Cocycle.leastPeriodModuli_iff, `SingleModulus.gap, `Cocycle.zero_return_gap, `PeriodicData.block_bound,
    `PeriodicData.integral_limit, `PeriodicData.invariant_cluster, `Spectral.visits,
    `Repeller.access, `Repeller.edge, `BackwardVolume.area, `BackwardVolume.comparison,
    `BackwardVolume.forbidden, `CutoffTransport.total, `EnergyData.dist_le,
    `Charts.Distortion.rescale, `Charts.first_crossing,
    `dyadic_bound, `Charts.diameter, `TrackChain.bound, `growth_bound,
    `Transport.uniform, `finite_restart, `Transport.complete, `Edge.exclude,
    `no_repeller, `mixing_of_iterate]
  for n in steps do
    unless used.contains (`OneSided ++ n) do throwError "Unreached step {n}"
  let imports := [`SmoothDynamics.JacobianSample.compare,
    `MeasureTheory.ae_tendsto_subadditiveLimit, `ProbabilityTheory.ae_ergodic_ergodicComponentKernel]
  for n in imports do
    unless used.contains n do throwError "Unreached dependency {n}"
  logInfo m!"The detection proof uses {steps.length} checked local steps and all {imports.length} required dependencies."
  let cone := ((traverseLocal env `OneSided.transitive_of_coneBlocks).run {}).2
  for n in [`ContractingCores.exponential_closing, `CyclicShadowing.closing,
      `Cocycle.detection_of_coneBlocks, `near_return, `ConeChain.expandingCone, `ExpandingCone.return_growth,
      `Cocycle.ExpandingCone_positive, `Cocycle.return_gap_lower] do
    unless cone.contains (`OneSided ++ n) do throwError "Missing from the cone argument: {n}"
  logInfo "The cone argument uses exponential closing, recurrence, the cone chain and return growth."
  let viaSplit := ((traverseLocal env `OneSided.transitive_of_splitting).run {}).2
  let splitSteps := [`adOp_norm, `Cocycle.conjugation_log, `MeasurableSplitting.toRateSplit,
      `MeasurableSplitting.top_le, `RateSplit.ae_good, `RateSplit.comparison_step, `ae_tempered,
      `profile_pair, `select_block, `block_middle, `RateSplit.block, `ConeChain.of_estimates,
      `Cocycle.HolderFrames.shadow_bound, `RateSplit.shadow_chain, `RateSplit.periodic_witness,
      `near_return, `ContractingCores.exponential_closing, `Cocycle.ExpandingCone_positive,
      `Cocycle.detection_of_splitting, `Cocycle.equation11_of_splitting, `mixing_of_eq11]
  for n in splitSteps do
    unless viaSplit.contains (`OneSided ++ n) do throwError "Missing from splitting proof: {n}"
  logInfo m!"The optional splitting proof uses all {splitSteps.length} checked steps."

/- Trace computational dependencies separately from the optional periodic
argument. The analytic slide input must never come from a scope converse. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let product := ((traverseLocal env `OneSided.BlockCharts.original_product).run {}).2
  let metricSteps := [`BlockCharts.boxes, `uniform_derivative_blocks, `uniform_blocks,
    `cross_step_of_derivative, `cross_perturbation, `cross_half, `cross_compare_pow, `cross_full,
    `cross_bound, `CrossCharts.trace, `CrossCharts.forward_graph, `CrossCharts.reverse,
    `CrossCharts.segment_bound, `CrossCharts.power_hyperbolic, `CrossCharts.eventually_power_rates,
    `CrossCharts.power_atlas, `CrossCharts.power_near, `CrossCharts.traced_arc,
    `BlockCharts.power_pairs, `asymptotic_power_iff, `PathAtlas.plaques, `Plaques.product]
  for n in metricSteps do
    unless product.contains (`OneSided ++ n) do throwError "Missing intrinsic product step {n}"
  for n in [`Repeller.edge, `MeasuredSlides.inputs, `BlockCharts.cocycle, `no_repeller,
      `BlockCharts.Gap, `LocalGraphBoxes, `OrbitRates.ofGraphs] do
    if product.contains (`OneSided ++ n) then throwError "Unexpected geometric dependency {n}"
  let mix := ((traverseLocal env `OneSided.BlockCharts.mixing_of_adapted).run {}).2
  for n in [`BlockCharts.adapted, `BlockCharts.power_pairs, `BlockCharts.equation11_iff,
      `BlockCharts.stableDerivative_eq, `BlockCharts.horizontal_eq, `BlockCharts.travel_derivative,
      `BlockCharts.derivative_at_center, `FiberCocycle.ContinuousInFrames.regular,
      `MeasuredSlides.inputs, `AtlasVolumeData.toBackwardVolume, `BackwardVolume.forbidden,
      `Transport.complete, `EnergyData.dist_le, `mixing_of_zero_rate, `OrbitBrackets.trace_endpoints] do
    unless mix.contains (`OneSided ++ n) do throwError "Missing block mixing step {n}"
  for n in [`measuredSlides_iff_transitive_power, `leafGeometry_of_transitive, `no_repeller_of_transitive,
      `BlockCharts.Gap, `BlockCharts.zeroRate_of_periodic, `Spectral.alternative,
      `mixing_of_shadowing_of_invariant_measure] do
    if mix.contains (`OneSided ++ n) then throwError "Unexpected block mixing dependency {n}"
  let cons := ((traverseLocal env `OneSided.BlockCharts.mixing_of_invariant_measure).run {}).2
  for n in [`openReturns_of_invariant_measure, `Itinerary.pseudoOrbit, `CrossCharts.shadowing] do
    unless cons.contains (`OneSided ++ n) do throwError "Missing conservative step {n}"
  for n in [`MeasuredSlides.inputs, `no_repeller, `BlockCharts.Gap, `BlockCharts.cocycle] do
    if cons.contains (`OneSided ++ n) then throwError "Unexpected conservative dependency {n}"
  let periodic := ((traverseLocal env `OneSided.BlockCharts.zeroRate_of_periodic).run {}).2
  for n in [`Cocycle.detection_of_splitting, `BlockCharts.exponential_closing,
      `CrossCharts.linear_closing, `CrossCharts.permutation_trace, `CrossCharts.expansive,
      `CrossCharts.trace, `CrossCharts.segment_bound] do
    unless periodic.contains (`OneSided ++ n) do throwError "Missing block periodic step {n}"
  logInfo m!"Verified {metricSteps.length} product steps, block mixing, conservative mixing and closing."
