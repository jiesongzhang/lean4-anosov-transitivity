import Lean.Replay
import Lean.Util.Path
import Lean.Util.FoldConsts

/-!
# Which modules actually contribute to the proofs?

Follow constant references in declaration *values* from the private olean
tables. This is a dependency report, separate from kernel rechecking.
References into Mathlib, Lean and other base packages are terminal. The
numbers include generated declarations and need not equal the size of a
minimal proof. A proof of a more general lemma can use fewer entries than
the specialization, or more entries than an alternate proof.
-/

open Lean

namespace ProofFootprint

def families : List Name :=
  [`OneSided, `SmoothDynamics, `PaperLib, `TauCeti, `OAI, `Gromov]

structure Db where
  seen : NameSet := {}
  entries : Std.HashMap Name (Name × ConstantInfo) := {}

partial def load (ref : IO.Ref Db) (m : Name) : IO Unit := do
  unless families.any (fun p ↦ p.isPrefixOf m) do return
  if (← ref.get).seen.contains m then return
  ref.modify fun db ↦ { db with seen := db.seen.insert m }
  let f ← findOLean m
  let mut files := #[f]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let file := level.adjustFileName f
    if ← file.pathExists then files := files.push file
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError s!"missing module {m}" else
  if parts[0].1.isModule && parts.size != 3 then
    throw <| IO.userError s!"missing private or server olean for {m}"
  for imp in parts[0].1.imports do load ref imp.module
  let data := parts[parts.size - 1].1
  for n in data.constNames, ci in data.constants do
    ref.modify fun db ↦ { db with entries := db.entries.insert n (m,ci) }


def Db.getModuleIdxFor? (db : Db) (n : Name) := db.entries[n]?.map Prod.fst
def Db.find? (db : Db) (n : Name) := db.entries[n]?.map Prod.snd

def checkEntry (n : Name) (info : ConstantInfo) : IO Unit := do
  if info matches .axiomInfo .. then throw <| IO.userError s!"Axiom {n}"
  if info.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"Placeholder {n}"

end ProofFootprint
open ProofFootprint
private def localName (env : Db) (n : Name) : Bool :=
  if let some idx := env.getModuleIdxFor? n then
    let m := idx
    (`OneSided).isPrefixOf m || m == `SmoothDynamics.JacobianDistortion ||
    m == `SmoothDynamics.StableGraph || m == `SmoothDynamics.BallVolume
  else false

/- Traverse the declarations actually used in the proof of the entry point.
The imported environment includes the private proof bodies. -/
private partial def traverseLocal (env : Db) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  unless localName env n do
    modify (·.insert n)
    return
  modify (·.insert n)
  if let some c := env.find? n then
    if let some v := c.value? (allowOpaque := true) then
      for m in v.getUsedConstants do traverseLocal env m

private def groupModule (env : Db) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  let m := idx
  return m == `OneSided.GromovGrowth || (`Gromov).isPrefixOf m

private partial def walkGrowth (env : Db) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n || !(groupModule env n) then return
  modify (·.insert n)
  if let some c := env.find? n then
    if let some e := c.value? (allowOpaque := true) then
      for i in e.getUsedConstants do walkGrowth env i

set_option maxHeartbeats 0 in
private def check0 (env : Db) : IO Unit := do
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut byMod : NameMap Nat := {}
  for (n, (_,info)) in env.entries do
    unless localName env n do continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := idx
    byMod := byMod.insert mod (byMod.getD mod 0 + 1)
    if info.isTheorem then thms := thms + 1
    if info.isUnsafe then throw <| IO.userError s!"Unsafe declaration {n}"
    if info.isPartial then
      if info.isTheorem || !n.toString.endsWith "._unsafe_rec" then
        throw <| IO.userError s!"Unexpected partial declaration {n}"
      IO.println s!"Compiler-generated recursion implementation (no theorem): {n}"
      continue
    checkEntry n info
    count := count + 1
  for mod in [
      `AbelianModel, `ActualDisks, `Adapted, `Adjoint, `AffineClassification,
      `AffineCover, `AffineNormalizer, `AffineRealization, `AffineShadow, `AffineStable,
      `AmbientCriterion, `AmbientFrames, `AmbientLipschitz, `AnosovCharts, `AnosovClassification,
      `AnosovMixing, `AnosovSplitting, `AnosovTransitivity, `AtlasTests, `AtlasTransitivity,
      `AtlasVolume, `BallLifting, `BallPoincare, `BallSegments, `BallSlope,
      `Basin, `BlockAtlas, `BlockBounds, `BlockCharts, `BlockChordBounds,
      `BlockChords, `BlockConjugate, `BlockCoordinates, `BlockDerivative, `BlockDiagonal,
      `BlockDifferential, `BlockHausdorff, `BlockLeafChart, `BlockMixing, `BlockPeriodic,
      `BlockPowers, `BlockRemainder, `BlockSelection, `BlockSettings, `BlockTransitivity,
      `BorelPoint, `BorelRotation, `Boundary, `Bracket, `BracketArea,
      `BundleHolder, `BundleHolderAdapted, `BundleHolderAlpha, `BundleHolderAlphaAdapted, `BundleHolderAlphaAtlas,
      `BundleHolderAlphaAuxiliary, `BundleHolderAlphaChart, `BundleHolderAlphaClassification, `BundleHolderAlphaColumns, `BundleHolderAlphaComparison,
      `BundleHolderAlphaComposition, `BundleHolderAlphaDerivative, `BundleHolderAlphaDynamics, `BundleHolderAlphaFrames, `BundleHolderAlphaInverse,
      `BundleHolderAlphaLipschitz, `BundleHolderAlphaOperations, `BundleHolderAlphaPositive, `BundleHolderAlphaProjector, `BundleHolderAlphaRanks,
      `BundleHolderAlphaRecurrence, `BundleHolderAlphaUniform, `BundleHolderAxes, `BundleHolderBounds, `BundleHolderChange,
      `BundleHolderCharts, `BundleHolderChoice, `BundleHolderColumns, `BundleHolderCompare, `BundleHolderConstruct,
      `BundleHolderExtend, `BundleHolderFrames, `BundleHolderGram, `BundleHolderLine, `BundleHolderLineBounded,
      `BundleHolderLineContraction, `BundleHolderLineFixed, `BundleHolderLineForward, `BundleHolderLineGraph, `BundleHolderLineHolonomy,
      `BundleHolderLineInverse, `BundleHolderLineLattice, `BundleHolderLineMetric, `BundleHolderLineModel, `BundleHolderLineRank,
      `BundleHolderLineSplitting, `BundleHolderLocal, `BundleHolderMetric, `BundleHolderNormalize, `BundleHolderOffDiagonal,
      `BundleHolderProjection, `BundleHolderProjector, `BundleHolderRank, `BundleHolderRecurrence, `BundleHolderRoot,
      `BundleHolderStep, `BundleHolderUniform, `BundleMetric, `BundleMetricAuxiliary, `BundleMetricDirections,
      `BundleMetricDistance, `BundleMetricDistortion, `BundleMetricJordan, `BundleMetricJordanAtlas, `BundleMetricJordanDerivative,
      `BundleMetricJordanFlat, `BundleMetricJordanRestriction, `BundleMetricJordanSplit, `BundleMetricJordanTangent, `BundleMetricLocal,
      `BundleMetricModel, `BundleMetricNorm, `BundleMetricPositive, `BundleMetricRate, `BundleMetricSection,
      `BundleMetricSmooth, `Canonical, `CenteredAtlas, `CenteredFamily, `CenteredLog,
      `CenteredMixing, `CenteredTransitivity, `CentralCoordinates, `ChangeOfVariables, `ChartLower,
      `ChartVolume, `ChordArea, `ChordTransportArea, `Classification, `ClassificationReduction,
      `ClosedAnosov, `ClosedClassification, `Closing, `CoarseContinuity, `CoarseDynamics,
      `CoarseOrbit, `Cocycle, `CompactSelection, `Comparison, `Cone,
      `ConeAssembly, `ConeRates, `ConjugateLift, `Conjugation, `ConservativeMixing,
      `Continuation, `ContinuousDynamics, `CoreArcs, `CoreDecay, `CoreTrap,
      `CoverConjugacy, `CoverSeparation, `CoverTransport, `CoverUniform, `CriticalMean,
      `CrossCharts, `CrossClosing, `CrossDisks, `CrossExpansive, `CrossPerturbation,
      `CrossSequence, `CrossShadowing, `CutoffBranch, `CutoffDisk, `CutoffEnergy,
      `CutoffPartition, `CyclicTracing, `DeckClassification, `DeckGenerators, `DeckRigidity,
      `Detection, `Direct, `DirectClassification, `DirectDistortion, `DirectMixing,
      `DirectionRate, `DiscreteRepresentation, `DiskArea, `DiskEstimates, `DiskExtension,
      `DiskMeasurable, `DiskScales, `DiskTransitivity, `Distortion, `Dyadic,
      `DynamicRealization, `Energy, `EnvelopeNorm, `Equation11, `ExactDegree,
      `Exclusion, `ExplicitClassification, `FiberCounting, `FiberProducts, `Fibers,
      `FixedScale, `FrameAtlas, `FrameCriterion, `FrameDifferential, `FrameEstimates,
      `FrameGerms, `FrameHolder, `FrameJoint, `FrameRegularity, `FrameSelection,
      `FrameSplitting, `FranksNewhouse, `FromSplitting, `FundamentalGrowth, `Gelfand,
      `GeometricCore, `Geometry, `GlobalHolder, `GraphArc, `GraphBox,
      `GraphCriterion, `GraphFrames, `GraphTangent, `GraphTransition, `GromovGrowth,
      `GroupInputs, `Growth, `HausdorffArea, `HausdorffDisks, `HolderClassification,
      `HolderFrames, `HolderLengthCriterion, `HolonomyBracket, `HolonomyChart, `HolonomyChords,
      `HolonomyDerivative, `HolonomyDisks, `HolonomyFrames, `HolonomyLimit, `HolonomyProduct,
      `HolonomySecants, `HolonomySlopes, `HolonomyStop, `HolonomyStrict, `HorizontalBorel,
      `HorizontalMetric, `HorizontalProbes, `IntegralLift, `IntrinsicBack, `IntrinsicBoxes,
      `IntrinsicLift, `IntrinsicMean, `IntrinsicPatch, `IntrinsicRegularity, `InvariantBlocks,
      `InvariantSubspaces, `InverseTorus, `JacobianFrames, `Jordan, `JordanBlocks,
      `JordanBounds, `JordanClassification, `JordanDerivative, `JordanDistortion, `JordanEigen,
      `JordanExact, `JordanIntegral, `JordanIntrinsic, `JordanLift, `JordanMixing,
      `JordanPlane, `JordanRealization, `JordanRestriction, `JordanSpectrum, `JordanStable,
      `JordanTorus, `JumpChords, `LateVisits, `LatticeGrowth, `LatticeMatching,
      `LeafBalls, `LeafCore, `LeafDifferential, `LeafDynamics, `LeafExtent,
      `LeafLength, `LeafMeasureSum, `LeafRadial, `LeafSecants, `LeafVariation,
      `LeafWindow, `LeastPeriod, `LiftNeighborhoods, `LiftPaths, `LiftSpectrum,
      `Lifting, `LinearClosing, `LinearCorrection, `LocalAddition, `LocalAdditionCentered,
      `LocalAdditionCompact, `LocalAdditionCoordinates, `LocalAdditionDerivative, `LocalAdditionDiffeomorph, `LocalAdditionFamily,
      `LocalAdditionHolder, `LocalAdditionHolderParameters, `LocalAdditionHolderStep, `LocalAdditionInverse, `LocalAdditionJoint,
      `LocalAdditionLog, `LocalAdditionParameters, `LocalAdditionPartition, `LocalAdditionPatch, `LocalAdditionRegularRow,
      `LocalAdditionSmoothLog, `LocalAdditionStep, `LocalCoordinates, `LocalCriterion, `LocalFrames,
      `LocalHolonomy, `LocalJumps, `LocalLengthCriterion, `LocalLengthMetric, `LocalMixing,
      `LocalProjections, `LocalRectangle, `LocalScale, `LocalVolume, `Main,
      `MalcevRep, `MalcevRepBlock, `MalcevRepChart, `MalcevRepCoordinates, `MalcevRepCube,
      `MalcevRepExact, `MalcevRepExtension, `MalcevRepFunctor, `MalcevRepGraph, `MalcevRepGrid,
      `MalcevRepGroup, `MalcevRepHaar, `MalcevRepHirsch, `MalcevRepImage, `MalcevRepJacobian,
      `MalcevRepKernel, `MalcevRepLog, `MalcevRepOrbit, `MalcevRepPoly, `MalcevRepPolynomial,
      `MalcevRepPowers, `MalcevRepRank, `MalcevRepReal, `MalcevRepRecurrence, `MalcevRepSummation,
      `MalcevRepTriangular, `MalcevRepUniversal, `ManifoldClassification, `ManifoldDerivative, `ManifoldRate,
      `ManifoldStable, `ManifoldStatement, `ManuscriptGeometry, `MarkedClassification, `MeanCharts,
      `MeanTransfer, `MeasuredCharts, `MeasuredMixing, `MetricChange, `MetricSpeed,
      `MinimalSaturated, `ModelRigidity, `ModelSpectrum, `NilCorrection, `NilCyclic,
      `NilTorsion, `NormalizedCharts, `NormalizedDisk, `NormalizedMean, `OrbitCounting,
      `OrbitDistance, `OrbitJoin, `OrbitLimits, `OrbitMatching, `OrbitShift,
      `OrbitSplice, `OrbitSubarc, `PaperClassification, `PaperLib, `Patch,
      `PatchRealization, `PathIndependence, `PathTransport, `Periodic, `Plaques,
      `Pointwise, `PointwiseClassification, `PointwiseCriterion, `PointwiseTangent, `PointwiseUniform,
      `PolynomialProduct, `PowerDisks, `PowerLengths, `PowerRates, `ProductCover,
      `ProductCoverAnalysis, `ProductCoverAnosov, `ProductCoverArcs, `ProductCoverAsymptotic, `ProductCoverAxes,
      `ProductCoverClassification, `ProductCoverConjugacy, `ProductCoverContinuation, `ProductCoverCriterion, `ProductCoverDeck,
      `ProductCoverDynamics, `ProductCoverFixed, `ProductCoverFundamental, `ProductCoverGeodesic, `ProductCoverGraphs,
      `ProductCoverHoles, `ProductCoverIntrinsic, `ProductCoverLegs, `ProductCoverLength, `ProductCoverLinear,
      `ProductCoverMetric, `ProductCoverMonodromy, `ProductCoverOuter, `ProductCoverPeriodic, `ProductCoverPolynomial,
      `ProductCoverPower, `ProductCoverProjection, `ProductCoverRadial, `ProductCoverRealize, `ProductCoverSections,
      `ProductCoverSegments, `ProductCoverShadow, `ProductCoverSimplyConnected, `ProductCoverSlices, `ProductCoverSubdivision,
      `ProductCoverTotal, `ProductCoverTracking, `ProductCoverTransfer, `ProductCoverTransport, `ProductCoverUnique,
      `Profiles, `ProjectedLog, `Radial, `RadialCutoff, `RadialDisk,
      `RankOneDistortion, `RateSplit, `RealHyperbolic, `RealPlaques, `Recenter,
      `RectangleGerms, `RegularCharts, `RegularReturns, `Rescale, `RescaledPatch,
      `ReverseSplitting, `RiemannianHorizontal, `RiemannianRate, `RiemannianTransitivity, `RootCount,
      `RootCountSpectrum, `RotatedCriterion, `RotatingPlane, `Scope, `ShadowCone,
      `SharpWordGrowth, `ShortTests, `SingularWitness, `SliceEstimates, `SlideConstruction,
      `SlideExtension, `SlidePrefix, `SlideSlice, `SlideTrace, `SmoothCriterion,
      `SomePartner, `Source, `SpatialDerivative, `Spectral, `SpectrumBridge,
      `SpectrumBridgeAbelian, `SpectrumBridgeAffineLift, `SpectrumBridgeAnosov, `SpectrumBridgeAutomatic, `SpectrumBridgeAutomaticCover,
      `SpectrumBridgeBoundary, `SpectrumBridgeBounded, `SpectrumBridgeBox, `SpectrumBridgeClassification, `SpectrumBridgeColor,
      `SpectrumBridgeCriterion, `SpectrumBridgeCutoff, `SpectrumBridgeCyclic, `SpectrumBridgeDimension, `SpectrumBridgeEnergy,
      `SpectrumBridgeFaces, `SpectrumBridgeFree, `SpectrumBridgeGlobalShadow, `SpectrumBridgeGraphs, `SpectrumBridgeGroup,
      `SpectrumBridgeGroupExpansive, `SpectrumBridgeHaar, `SpectrumBridgeInteger, `SpectrumBridgeIntrinsic, `SpectrumBridgeIterate,
      `SpectrumBridgeLattice, `SpectrumBridgeLeaf, `SpectrumBridgeLinear, `SpectrumBridgeLinearExpansive, `SpectrumBridgeLinearGap,
      `SpectrumBridgeMeans, `SpectrumBridgeModel, `SpectrumBridgeOpenOrbit, `SpectrumBridgeOrbit, `SpectrumBridgeOrigin,
      `SpectrumBridgePivot, `SpectrumBridgePowers, `SpectrumBridgeRank, `SpectrumBridgeSimplex, `SpectrumBridgeSource,
      `SpectrumBridgeSourceBlock, `SpectrumBridgeSourceScale, `SpectrumBridgeStability, `SpectrumBridgeSteps, `SpectrumBridgeTangent,
      `SpectrumBridgeTorsion, `SpectrumBridgeTorusDimension, `SpectrumBridgeTorusGroup, `SpectrumBridgeTwist, `SpectrumBridgeVirtual,
      `SpectrumBridgeVirtualClassification, `SpectrumBridgeVirtualLiminf, `SpectrumExhaustion, `Splitting, `StableCoordinates,
      `StableHolder, `StableJacobian, `StableLimit, `StableModel, `StablePartners,
      `StablePowers, `StableRestriction, `StableRoots, `StableStretch, `StableTangent,
      `StableUniform, `StatementA, `Stretch, `StrictTravel, `Subexponential,
      `SuppliedRestriction, `TangentCone, `TangentMetric, `TangentOnto, `Tempered,
      `TheoremA, `TopologicalSource, `TorusClassification, `TorusDescent, `TorusHolonomy,
      `TorusNormalizer, `TorusOrbits, `TorusProjection, `Tracks, `Transitivity,
      `TranslationQuotient, `TransportVariation, `UniformBlocks, `UniformFamily, `UniformGraph,
      `UniversalConjugacy, `UniversalDeck, `UnstableRegular, `UnstableRegularAllPoints, `UnstableRegularAmbient,
      `UnstableRegularAnosov, `UnstableRegularApprox, `UnstableRegularAtlas, `UnstableRegularAxes, `UnstableRegularBoxes,
      `UnstableRegularBunching, `UnstableRegularBundleChart, `UnstableRegularCalculus, `UnstableRegularCentered, `UnstableRegularCompact,
      `UnstableRegularCoordinateEstimate, `UnstableRegularCoordinateStep, `UnstableRegularFrames, `UnstableRegularGerm, `UnstableRegularGraph,
      `UnstableRegularHolonomy, `UnstableRegularImmersion, `UnstableRegularIsometry, `UnstableRegularJacobian, `UnstableRegularJet,
      `UnstableRegularLeaves, `UnstableRegularLemma, `UnstableRegularLocal, `UnstableRegularOperator, `UnstableRegularOriginal,
      `UnstableRegularParam, `UnstableRegularPower, `UnstableRegularStep, `UnstableRegularStraighten, `UnstableRegularSystems,
      `UnstableRegularTransport, `UnstableRegularTrivialization, `UnstableRestriction, `VectorModel, `VectorModelAdjoint,
      `VectorModelAutomorphism, `VectorModelAverage, `VectorModelCanonical, `VectorModelCentral, `VectorModelCharacter,
      `VectorModelCharacteristic, `VectorModelChart, `VectorModelClassification, `VectorModelCocycle, `VectorModelCompletion,
      `VectorModelContraction, `VectorModelData, `VectorModelDecay, `VectorModelDeck, `VectorModelDeckLift,
      `VectorModelFixed, `VectorModelGeometry, `VectorModelGraph, `VectorModelGroup, `VectorModelHaar,
      `VectorModelHull, `VectorModelInfinitesimal, `VectorModelInfranil, `VectorModelJacobi, `VectorModelJacobian,
      `VectorModelLattice, `VectorModelLatticeUnique, `VectorModelLength, `VectorModelLine, `VectorModelLog,
      `VectorModelMalcev, `VectorModelMetric, `VectorModelNet, `VectorModelNilpotent, `VectorModelNormalizer,
      `VectorModelOrbit, `VectorModelProper, `VectorModelQuotient, `VectorModelRealForm, `VectorModelRealization,
      `VectorModelRoots, `VectorModelSegments, `VectorModelSpan, `VectorModelStable, `VectorModelSubgroup,
      `VectorModelTrotter, `Volume, `VolumeCover, `WordGrowth] do
    let m := `OneSided ++ mod
    unless byMod.contains m do throw <| IO.userError s!"Missing module {m}"
    IO.println s!"{m}  {byMod.getD m 0} declarations"
  for m in [`SmoothDynamics.JacobianDistortion, `SmoothDynamics.StableGraph, `SmoothDynamics.BallVolume] do
    unless byMod.contains m do throw <| IO.userError s!"Missing shared module {m}"
    IO.println s!"{m}  {byMod.getD m 0} declarations"
  IO.println s!"Direct local check passed for {count} declarations ({thms} theorems, including generated ones)."
  let simple := ((traverseLocal env `OneSided.hit_of_zero_rate).run {}).2
  let simpleSteps := [`Cocycle.subexp_of_eq11, `no_repeller_of_eq11,
    `OrbitBrackets.transitive_or_repeller, `minimal_saturated, `OrbitBrackets.core_decay,
    `OrbitBrackets.core_trap, `lateSet.saturated, `OrbitBrackets.late_visits, `Repeller.edge,
    `BackwardVolume.forbidden, `EnergyData.dist_le, `Charts.diameter, `growth_bound,
    `Transport.complete, `Edge.exclude, `no_repeller, `of_iterate]
  for n in simpleSteps do
    unless simple.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing from transitivity: {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `mixing_of_iterate, `mixing_of_eq11,
      `Mixing.transitive, `transitive_of_eq11, `Cocycle.subexp_of_detection] do
    if simple.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected transitivity dependency: {n}"
  IO.println s!"Transitivity alone uses all {simpleSteps.length} tested steps, without the mixing proof."
  let mix := ((traverseLocal env `OneSided.mixing_of_measured_graphs).run {}).2
  for n in [`mixing_of_zero_rate, `OrbitBrackets.mixing_of_transitive,
      `OrbitBrackets.trace_endpoints, `Itinerary.eventually, `eventually_of_local_returns,
      `OrbitBrackets.transitive_or_repeller, `mixing_of_iterate, `no_repeller_of_eq11,
      `Transport.complete, `EnergyData.dist_le, `MeasuredCharts.toCharts] do
    unless mix.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing direct mixing step {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `Spectral.visits, `mixing_of_eq11,
      `measuredSlides_iff_transitive_power, `no_repeller_of_transitive, `leafGeometry_of_transitive,
      `Cocycle.subexp_of_detection] do
    if mix.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected direct mixing dependency {n}"
  IO.println "Direct mixing uses endpoint tracing and connectedness without cyclic source data."
  let poly := ((traverseLocal env `OneSided.LiftedProduct.polynomial_of_eq11).run {}).2
  for n in [`LiftedProduct.polynomial_global_product, `LiftedProduct.stable_projection,
      `LiftedProduct.unstable_projection, `polynomial_of_cross_bounds, `growth_bound,
      `LiftedProduct.smallTransport_of_profiles, `LiftedProduct.CoverCharts.diameter,
      `Cocycle.subexp_of_eq11, `EnergyData.dist_le] do
    unless poly.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing polynomial product step {n}"
  for n in [`BackwardVolume.forbidden, `Charts.diameter, `no_repeller] do
    if poly.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected basin dependency {n}"
  let model := ((traverseLocal env `OneSided.abelian_model_of_eq11).run {}).2
  for n in [`model_modulus_of_eq11, `model_spectrum_of_eq11, `ModelComparison.sum_le,
      `ModelComparison.translation_lower, `translated_cutoff_zero, `translation_rate_bound,
      `abelian_model_of_single_modulus, `derived_le_unstable_of_single_modulus,
      `bracket_mem_product_eigenspace, `log_commutator_mem_derived, `abelian_model_of_lattice,
      `lattice_commute_of_contraction, `span_mod_derived_of_compact_representatives,
      `abelian_of_commuting_mod_derived] do
    unless model.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing algebraic model step {n}"
  IO.println "Polynomial product and model rigidity dependencies verified."
  let topo := ((traverseLocal env `OneSided.transitive_or_repeller_of_topologicalAnosov).run {}).2
  for n in [`minimal_saturated, `bracket_of_shadowing, `coreDecay_of_expansive, `lateSet.saturated_of_uniform,
      `SaturatedCore.late_visits, `UniformBrackets.core_trap, `SaturatedCore.transitive_or_repeller] do
    unless topo.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing topo dependency {n}"
  for n in [`OrbitBrackets.core_decay, `OrbitBrackets.core_trap, `Spectral.mixing] do
    if topo.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected topo dependency {n}"
  for n in [`Dynamics.IsTwoSidedExpansiveWith.exists_uniform_plaque_contraction,
      `Dynamics.HasTwoSidedShadowing.hasCanonicalCoordinates] do
    unless topo.contains n do throw <| IO.userError s!"Missing PaperLib dependency {n}"
    if simple.contains n then throw <| IO.userError s!"Unexpected PaperLib dependency {n}"
  IO.println "Topological dependencies correct."

  let graph := ((traverseLocal env `OneSided.transitive_of_graphs).run {}).2
  let graphSteps := [`transitive_of_zero_rate, `OrbitRates.ofGraphs, `coreArcs_of_local_graphs,
    `GraphBox.arc, `graph_arc, `OrbitRates.intersections, `bracket_of_shadowing, `PathAtlas.plaques,
    `OrbitLeaf.segments, `OrbitLeaf.compact_ball, `PathAtlas.bounded_lift, `reach_closed, `Reach.join]
  for n in graphSteps do
    unless graph.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing graph step {n}"
  for n in [`SmoothDynamics.StableGraph.IsCrossContracting.exists_graph,
      `Dynamics.HasTwoSidedShadowing.hasCanonicalCoordinates] do
    unless graph.contains n do throw <| IO.userError s!"Missing graph dependency {n}"
  IO.println s!"Graph construction passes {graphSteps.length} local and two external dependency checks."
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
    unless measured.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing measured step {n}"
  for n in [`Spectral.mixing, `Spectral.alternative, `mixing_of_iterate, `mixing_of_eq11,
      `Mixing.transitive, `transitive_of_eq11, `Cocycle.subexp_of_detection] do
    if measured.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected measured dependency {n}"
  for n in [`measuredSlides_iff_transitive_power, `leafGeometry_of_transitive, `no_repeller_of_transitive] do
    if measured.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected scope dependency {n}"
  IO.println s!"Measured charts use all {measuredSteps.length} tested steps."
  let energy := ((traverseLocal env `OneSided.EnergyData.dist_le_of_charts).run {}).2
  for n in [`EnergyData.of_charts, `LocalPoincare.of_charts, `LeafVolumeCharts.doubling,
      `LeafVolumeCharts.lower, `LeafVolumeCharts.upper, `CutoffTransport.lip, `EnergyData.dist_le] do
    unless energy.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing local volume step {n}"
  unless energy.contains `SmoothDynamics.BallVolume.chart_bound do throw <| IO.userError s!"Missing ball estimate"
  IO.println "Local volume and conditional energy dependencies verified."
  let direct := ((traverseLocal env `OneSided.transitive_of_eq11).run {}).2
  let directSteps := [`Cocycle.subexp_of_eq11, `Cocycle.envelope_eq_Ks, `Cocycle.attained,
    `Subexp.of_tendsto_zero, `Subexp.envelope, `Subexp.iterate, `no_repeller_of_eq11,
    `Repeller.edge, `BackwardVolume.forbidden, `EnergyData.dist_le, `Charts.diameter,
    `growth_bound, `Transport.complete, `Edge.exclude, `no_repeller,
    `Spectral.mixing, `mixing_of_iterate, `mixing_of_eq11]
  for n in directSteps do
    unless direct.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing from (1.1) proof: {n}"
  IO.println s!"The direct proof uses all {directSteps.length} checked steps from (1.1) to transitivity."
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
    unless used.contains (`OneSided ++ n) do throw <| IO.userError s!"Unreached step {n}"
  let imports := [`SmoothDynamics.JacobianSample.compare,
    `MeasureTheory.ae_tendsto_subadditiveLimit, `ProbabilityTheory.ae_ergodic_ergodicComponentKernel]
  for n in imports do
    unless used.contains n do throw <| IO.userError s!"Unreached dependency {n}"
  IO.println s!"The detection proof uses {steps.length} checked local steps and all {imports.length} required dependencies."
  let cone := ((traverseLocal env `OneSided.transitive_of_coneBlocks).run {}).2
  for n in [`ContractingCores.exponential_closing, `CyclicShadowing.closing,
      `Cocycle.detection_of_coneBlocks, `near_return, `ConeChain.expandingCone, `ExpandingCone.return_growth,
      `Cocycle.ExpandingCone_positive, `Cocycle.return_gap_lower] do
    unless cone.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing from the cone argument: {n}"
  IO.println "The cone argument uses exponential closing, recurrence, the cone chain and return growth."
  let viaSplit := ((traverseLocal env `OneSided.transitive_of_splitting).run {}).2
  let splitSteps := [`adOp_norm, `Cocycle.conjugation_log, `MeasurableSplitting.toRateSplit,
      `MeasurableSplitting.top_le, `RateSplit.ae_good, `RateSplit.comparison_step, `ae_tempered,
      `profile_pair, `select_block, `block_middle, `RateSplit.block, `ConeChain.of_estimates,
      `Cocycle.HolderFrames.shadow_bound, `RateSplit.shadow_chain, `RateSplit.periodic_witness,
      `near_return, `ContractingCores.exponential_closing, `Cocycle.ExpandingCone_positive,
      `Cocycle.detection_of_splitting, `Cocycle.equation11_of_splitting, `mixing_of_eq11]
  for n in splitSteps do
    unless viaSplit.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing from splitting proof: {n}"
  IO.println s!"The optional splitting proof uses all {splitSteps.length} checked steps."


set_option maxHeartbeats 0 in
private def check1 (env : Db) : IO Unit := do
  let product := ((traverseLocal env `OneSided.BlockCharts.original_product).run {}).2
  let metricSteps := [`BlockCharts.boxes, `uniform_derivative_blocks, `uniform_blocks,
    `cross_step_of_derivative, `cross_perturbation, `cross_half, `cross_compare_pow, `cross_full,
    `cross_bound, `CrossCharts.trace, `CrossCharts.forward_graph, `CrossCharts.reverse,
    `CrossCharts.segment_bound, `CrossCharts.power_hyperbolic, `CrossCharts.eventually_power_rates,
    `CrossCharts.power_atlas, `CrossCharts.power_near, `CrossCharts.traced_arc,
    `BlockCharts.power_pairs, `asymptotic_power_iff, `PathAtlas.plaques, `Plaques.product]
  for n in metricSteps do
    unless product.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing intrinsic product step {n}"
  for n in [`Repeller.edge, `MeasuredSlides.inputs, `BlockCharts.cocycle, `no_repeller,
      `BlockCharts.Gap, `LocalGraphBoxes, `OrbitRates.ofGraphs] do
    if product.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected geometric dependency {n}"
  let mix := ((traverseLocal env `OneSided.BlockCharts.mixing_of_adapted).run {}).2
  for n in [`BlockCharts.adapted, `BlockCharts.power_pairs, `BlockCharts.equation11_iff,
      `BlockCharts.stableDerivative_eq, `BlockCharts.horizontal_eq, `BlockCharts.travel_derivative,
      `BlockCharts.derivative_at_center, `FiberCocycle.ContinuousInFrames.regular,
      `MeasuredSlides.inputs, `AtlasVolumeData.toBackwardVolume, `BackwardVolume.forbidden,
      `Transport.complete, `EnergyData.dist_le, `mixing_of_zero_rate, `OrbitBrackets.trace_endpoints] do
    unless mix.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing block mixing step {n}"
  for n in [`measuredSlides_iff_transitive_power, `leafGeometry_of_transitive, `no_repeller_of_transitive,
      `BlockCharts.Gap, `BlockCharts.zeroRate_of_periodic, `Spectral.alternative,
      `mixing_of_shadowing_of_invariant_measure] do
    if mix.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected block mixing dependency {n}"
  let cons := ((traverseLocal env `OneSided.BlockCharts.mixing_of_invariant_measure).run {}).2
  for n in [`openReturns_of_invariant_measure, `Itinerary.pseudoOrbit, `CrossCharts.shadowing] do
    unless cons.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing conservative step {n}"
  for n in [`MeasuredSlides.inputs, `no_repeller, `BlockCharts.Gap, `BlockCharts.cocycle] do
    if cons.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected conservative dependency {n}"
  let periodic := ((traverseLocal env `OneSided.BlockCharts.zeroRate_of_periodic).run {}).2
  for n in [`Cocycle.detection_of_splitting, `BlockCharts.exponential_closing,
      `CrossCharts.linear_closing, `CrossCharts.permutation_trace, `CrossCharts.expansive,
      `CrossCharts.trace, `CrossCharts.segment_bound] do
    unless periodic.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing block periodic step {n}"
  IO.println s!"Verified {metricSteps.length} product steps, block mixing, conservative mixing and closing."


set_option maxHeartbeats 0 in
private def check2 (env : Db) : IO Unit := do
  let used := ((traverseLocal env `OneSided.CenteredFamily.transitive).run {}).2
  let required := [`CenteredFamily.realize, `CenteredFamily.atlas, `CenteredFamily.common_radius,
    `CenteredFamily.uniform_bounds, `lift_of_lower, `riemannian_ball_preconnected,
    `AnosovSplitting.horizontal_of_local_derivative, `AnosovSplitting.ProjectedLog.compare,
    `FrameAtlas.Smooth.joint, `FrameAtlas.Horizontal.horizontal_power,
    `AnosovSplitting.eventual_transitive, `AnosovSplitting.powers, `FrameAtlas.Adapted.realize,
    `FrameAtlas.Adapted.diagonal, `FrameAtlas.Smooth.derivative, `invariant_blocks,
    `FrameAtlas.blocks, `nearest_on_compact, `eventually_of_compact_fibers,
    `FrameAtlas.Horizontal.chords, `BlockCharts.JumpChords.holder,
    `stableSpace.Equation11.power, `BlockCharts.transitive_of_riemannian,
    `BlockCharts.LocalCoordinates.strict, `BlockCharts.horizontal_of_tangent,
    `BlockCharts.HolderChords.distortion_eq, `BlockCharts.condition_restriction,
    `BlockCharts.transitive_of_local_charts, `BlockCharts.HolderChords.rotated_frames,
    `BlockCharts.HolderChords.stable_holder, `BlockCharts.Settings.hasSlides,
    `Cocycle.StepCharts.uniform_holonomy, `Cocycle.StepCharts.Chords.strict,
    `Cocycle.StepCharts.Chords.transport_derivative, `DiskExtension.exists_pos,
    `TangentAtlas.smoothTests, `DiskScales.system, `BlockCharts.hausdorffDisks,
    `SlidePrefix.extend, `SlidePrefix.terminal_box, `SmoothDisk.intrinsic_mean,
    `BallPoincare.mean, `MeasuredSlides.inputs, `EnergyData.dist_le,
    `Transport.complete, `BackwardVolume.forbidden]
  for n in required do
    unless used.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing local construction {n}"
  for n in [`measuredSlides_iff_transitive_power, `leafGeometry_of_transitive,
      `no_repeller_of_transitive, `Spectral.alternative, `BlockCharts.Gap,
      `mixing_of_shadowing_of_invariant_measure, `BlockCharts.exponential_closing,
      `Cocycle.detection_of_splitting, `BlockCharts.zeroRate_of_periodic] do
    if used.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected dependency {n}"
  IO.println s!"Checked {required.length} steps from the tangent splitting through local slides and energy."
  let periods := ((traverseLocal env `OneSided.CenteredFamily.all_large_periods).run {}).2
  for n in [`AnosovSplitting.mixing, `AnosovSplitting.projectedLog_of_holder,
      `AnosovSplitting.transitive, `Mixing.eventually_minimalPeriod,
      `topologicalAnosov_of_power, `openReturns_of_transitive] do
    unless periods.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing period step {n}"
  let lengths := ((traverseLocal env `OneSided.CenteredFamily.mixing_of_lengths).run {}).2
  for n in [`CenteredFamily.obstruction, `stableSpace.LocalLengths.power,
      `stableSpace.equation11_iff_power, `AnosovSplitting.stable_eq,
      `FiberCocycle.condition_le_iff_stretch] do
    unless lengths.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing stretch step {n}"
  IO.println "Checked pointwise lengths, mixing at the original time scale and least periods."
  let joint := ((traverseLocal env `OneSided.CenteredFamily.consequences_of_liminf).run {}).2
  for n in [`AnosovSplitting.holderProjection_of_frames, `AnosovSplitting.projectedLog_of_holder,
      `stableSpace.localLengths_of_liminf, `CenteredFamily.equation11_of_lengths,
      `CenteredFamily.mixing, `Mixing.eventually_minimalPeriod] do
    unless joint.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing local frame step {n}"
  IO.println "Verified the local frame criterion, pointwise lower limit and all three conclusions."


set_option maxHeartbeats 0 in
private def check3 (env : Db) : IO Unit := do
  let main := ((traverseLocal env `OneSided.AnosovSplitting.paper_classification).run {}).2
  let steps := [`CenteredFamily.theoremA, `CenteredFamily.realize,
    `AnosovSplitting.quantitativePower, `ProductCover.HasQuantitativePower.growth,
    `ProductCover.Continuation.fiber_count, `ProductCover.polynomial_of_deck,
    `MalcevLattice.characteristic_of_virtual, `ProductCover.HasQuantitativePower.finite_kernel,
    `DiscreteRepresentationTheorem.completion, `LogCoordinates.GroupChart.discrete_completion,
    `LogCoordinates.GroupChart.extend_lattice, `MalcevLattice.of_uniform,
    `ProductCover.HasQuantitativePower.affine_of_lattice,
    `ProductCover.HasQuantitativePower.automatic_hyperbolic,
    `ProductCover.HasQuantitativePower.affine_quotient, `OrbitNet.conjugacy,
    `LogCoordinates.GroupChart.affine_global_shadow, `AnosovSplitting.classification_of_infranil,
    `LogCoordinates.GroupChart.lie_nilpotent, `AnosovSplitting.classification_of_exponential,
    `AnosovSplitting.stable_dimension, `AnosovSplitting.one_circle,
    `abelian_model_of_intertwining, `AffineCover.classification_of_log,
    `TorusClassification.dimension]
  for n in steps do
    unless main.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing classification step {n}"
  let alt := ((traverseLocal env `OneSided.CenteredFamily.direct_classification).run {}).2
  for n in [`MalcevLattice.match_translation,`MalcevLattice.affine_deck,
      `MalcevLattice.dynamic_realization,`AnosovSplitting.classification_of_nilpotent] do
    unless alt.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing alternative step {n}"
  for n in [`MalcevLattice.exact_offsets,`ProductCover.HasQuantitativePower.affine_of_lattice] do
    if alt.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected alternative dependency {n}"
  let crit := ((traverseLocal env `OneSided.AnosovSplitting.classification_criterion).run {}).2
  for n in [`TorusClassification.fundamental,`AnosovSplitting.classification_of_virtually_abelian,
      `SpectrumBridge.Integer.free_core,`SpectrumBridge.Integer.model] do
    unless crit.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing criterion step {n}"
  for n in [`AnosovSplitting.paper_classification,`ProductCover.HasQuantitativePower.infranil,
      `DiscreteRepresentationTheorem.completion] do
    if crit.contains (`OneSided ++ n) then throw <| IO.userError s!"Unexpected criterion dependency {n}"
  IO.println s!"Verified {steps.length} classification steps, the second realization and the equivalence."

set_option maxHeartbeats 0 in
private def check4 (env : Db) : IO Unit := do
  let main := ((traverseLocal env `OneSided.AnosovSplitting.theoremA).run {}).2
  for n in [`AnosovSplitting.nontrivial_of_stable,`AnosovSplitting.paper_classification] do
    unless main.contains (`OneSided ++ n) do throw <| IO.userError s!"Missing paper step {n}"
  IO.println "Verified stable rank and the final theorem statement."


set_option maxHeartbeats 0 in
private def check5 (env : Db) : IO Unit := do
  let main := ((traverseLocal env `OneSided.AnosovSplitting.theoremA_explicit).run {}).2
  let steps := [`OneSided.AnosovSplitting.theoremA,
    `OneSided.AnosovSplitting.smooth_replacement,
    `OneSided.BundleMetric.equation11_iff,
    `OneSided.AnosovSplitting.localCharts,
    `OneSided.AnosovSplitting.localCharts_of_frames,
    `OneSided.AnosovSplitting.holder_and_adapted,
    `OneSided.growthTheorem, `OneSided.PolynomialGrowth.virtuallyNilpotent,
    `FormalConjecturesCheck.gromov_forward,
    `OneSided.discreteRepresentation, `OneSided.MalcevRep.representation,
    `OneSided.nil_torsion_quotient, `OneSided.nil_cyclic_induction,
    `OneSided.MalcevRep.Coordinates.extend,
    `OAI.CriticalPercolation.nilpotent_subgroup_fg,
    `OneSided.TorusClassification.integer_spectrum,
    `OneSided.isRoot_integer_iff, `OneSided.integral_lift_matrix]
  for n in steps do
    unless main.contains n do throw <| IO.userError s!"Missing explicit classification dependency {n}"
    IO.println s!"Theorem A uses {n}"
  let dyn := ((traverseLocal env `OneSided.AnosovSplitting.stable_dynamics).run {}).2
  for n in [`OneSided.growthTheorem, `FormalConjecturesCheck.gromov_forward,
      `OneSided.discreteRepresentation, `OneSided.AnosovSplitting.theoremA] do
    if dyn.contains n then throw <| IO.userError s!"Unexpected group dependency {n}"
  IO.println s!"Checked {steps.length} additional proof dependencies and the independent dynamics route."


set_option maxHeartbeats 0 in
private def check6 (env : Db) : IO Unit := do
  let main := ((traverseLocal env `OneSided.manifoldTheorem).run {}).2
  for n in [`OneSided.AnosovSplitting.theoremA,
      `OneSided.AnosovSplitting.direct_equation11_iff,
      `OneSided.AnosovSplitting.backwardNorm,
      `OneSided.AnosovSplitting.model_root_count,
      `OneSided.TorusClassification.fibres, `OneSided.TorusClassification.intertwines] do
    unless main.contains n do throw <| IO.userError s!"Missing manifold dependency {n}"
  let some ci := env.find? `OneSided.ManifoldStatement | throw <| IO.userError s!"Missing statement"
  let some v := ci.value? (allowOpaque := true) | throw <| IO.userError s!"Missing statement body"
  -- Lean factors proofs of typeclass and coercion obligations into
  -- auxiliary declarations in the statement module. No other project
  -- module may occur in the definition.
  let home := env.getModuleIdxFor? `OneSided.ManifoldStatement
  for n in v.getUsedConstants do
    if localName env n then
      unless env.getModuleIdxFor? n == home &&
          n.toString.startsWith "OneSided.ManifoldStatement._proof_" do
        throw <| IO.userError s!"Project constant in standalone proposition {n}"
  IO.println "Standalone manifold statement checked. The proof uses Theorem A, the endpoint differential, the orbit fibres, and both algebraic multiplicities."

set_option maxHeartbeats 0 in
private def check7 (env : Db) : IO Unit := do
  let reached := ((walkGrowth env `OneSided.growthTheorem).run {}).2
  let expected := [`OneSided.PolynomialGrowth.virtuallyNilpotent,
    `FormalConjecturesCheck.gromov_forward, `FormalConjecturesCheck.coe_normGen_pow,
    `GeneratesNS.main_gromov_theorem, `GeneratesNS.theorem_3_1,
    `GeneratesNS.three_two_kernel_poly_growth, `GeneratesNS.three_two_gamma_m_generates,
    `GeneratesNS.exists_theorem_3_1_input, `GeneratesNS.exists_nontrivial_harmonic,
    `GeneratesNS.theorem_3_23, `GeneratesNS.theorem_3_8_real,
    `compact_lie_virtually_abelian, `unipotent_commutator_trivial]
  for n in expected do
    unless reached.contains n do throw <| IO.userError s!"Missing growth dependency {n}"
    IO.println s!"Growth proof uses {n}"
  let mut count := 0
  for (n, (_,info)) in env.entries do
    unless info.isTheorem && groupModule env n do continue
    checkEntry n info
    count := count + 1
  IO.println s!"Growth proof passed {expected.length} dependency checks. Audited {count} theorem entries."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let ref ← IO.mkRef ({} : Db)
  load ref `OneSided
  let db ← ref.get
  for (n,(_,ci)) in db.entries do checkEntry n ci
  check0 db
  check1 db
  check2 db
  check3 db
  check4 db
  check5 db
  check6 db
  check7 db
