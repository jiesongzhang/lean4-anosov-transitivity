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

open Lean Elab Command

private def localName (env : Environment) (n : Name) : Bool :=
  if let some idx := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[idx.toNat]!
    (`OneSided).isPrefixOf m || m == `SmoothDynamics.JacobianDistortion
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
  for mod in [`CoreDecay, `CoreTrap, `MinimalSaturated, `LateVisits, `Source,
      `Direct, `Pointwise, `Equation11, `LeafCore, `FiberProducts,
      `Adapted, `Adjoint, `Basin, `BlockSelection, `Boundary, `Bracket,
      `ChangeOfVariables, `Closing, `Cocycle, `Comparison, `Cone, `ConeAssembly, `Conjugation,
      `Continuation, `Detection, `Distortion, `Dyadic, `Energy, `EnvelopeNorm, `Exclusion,
      `Fibers, `FromSplitting, `Gelfand, `GeometricCore, `Geometry, `GlobalHolder, `Growth,
      `LeastPeriod, `Lifting, `LocalScale, `Main, `MetricChange, `PaperLib, `Patch, `Periodic,
      `Plaques, `Profiles, `Radial, `RateSplit, `RegularReturns, `Rescale, `ShadowCone,
      `Spectral, `Splitting, `Subexponential, `Tempered, `Tracks, `Transitivity, `Volume] do
    let m := `OneSided ++ mod
    unless byMod.contains m do throwError "Missing module {m}"
    logInfo m!"{m}  {byMod.getD m 0} declarations"
  unless byMod.contains `SmoothDynamics.JacobianDistortion do throwError "Missing Jacobian module"
  logInfo m!"SmoothDynamics.JacobianDistortion  {byMod.getD `SmoothDynamics.JacobianDistortion 0} declarations"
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
