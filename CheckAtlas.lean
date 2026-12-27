import OneSided.AtlasTransitivity
import OneSided.LeafExtent
import OneSided.LeafVariation
import OneSided.LocalVolume
import OneSided.MeasuredCharts
import OneSided.Scope
import Lean

/- Verify both the repeller-free metric result and the conditional
transitivity theorem at the actual fixed-time distortion supremum. -/
open OneSided Filter Set
open scoped Topology

example {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
    (R : OrbitRates g) (graphs : LocalGraphBoxes g R.γ)
    (hs : Dynamics.HasTwoSidedShadowing g) (U : BackwardRate g R.γ) :
    ∃ W : Plaques g, (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧
      LocalProduct g W.S W.o W.incl :=
  graph_plaques R graphs hs U

example {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M ≃ₜ M} (C : Cocycle (⇑f) E) {N : ℕ}
    (R : OrbitRates (power f N)) (graphs : LocalGraphBoxes (power f N) R.γ)
    (hs : Dynamics.HasTwoSidedShadowing (power f N)) (U : BackwardRate (power f N) R.γ)
    (I : SlideInputs (R.ofGraphs graphs) (R.intersections hs U)
      (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : Tendsto (fun n : ℕ =>
      Real.log (⨆ x, ‖(segment f C.step n x).toContinuousLinearMap‖ *
        ‖(segment f C.step n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ V W : Set M, IsOpen V → V.Nonempty → IsOpen W → W.Nonempty →
      ∃ n : ℕ, ∃ x ∈ V, f^[n] x ∈ W :=
  transitive_iff.mp (transitive_of_graphs C R graphs hs U I h)

#check OneSided.transitive_or_repeller_of_topologicalAnosov
#check OneSided.transitive_of_measured_charts
#check OneSided.transitive_of_measured_graphs
#check OneSided.PathAtlas.full_radii
#check OneSided.measuredSlides_iff_transitive_power
#print axioms OneSided.transitive_of_measured_graphs
#print axioms OneSided.PathAtlas.full_radii
#print axioms OneSided.measuredSlides_iff_transitive_power
#print axioms OneSided.transitive_of_measured_charts
#print axioms OneSided.transitive_or_repeller_of_topologicalAnosov
#print axioms OneSided.FixedScale.shadowing
#print axioms OneSided.AtlasVolumeData.forbidden
#print axioms OneSided.PathAtlas.intersection_subsingleton
#check OneSided.graph_plaques
#check OneSided.transitive_of_graphs
#print axioms OneSided.graph_plaques
#print axioms OneSided.transitive_of_graphs
#print axioms OneSided.transitive_of_fiber_charts
#print axioms OneSided.OrbitLeaf.least_ambient_variation
#print axioms OneSided.OrbitLeaf.variation_eq_ambient
#print axioms OneSided.PathAtlas.radial_of_nontrivial
#print axioms OneSided.EnergyData.dist_le_of_charts
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`OneSided.Spectral, `OneSided.GeometricCore, `OneSided.Subexponential,
    `PaperLib.Probability, `TauCeti, `OneSided.PaperLib, `OneSided.Periodic,
    `OneSided.Cocycle, `OneSided.LeastPeriod, `OneSided.Gelfand, `OneSided.Detection,
    `OneSided.Cone, `OneSided.Closing, `OneSided.RegularReturns,
    `OneSided.Splitting, `OneSided.FromSplitting]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "The atlas proof imported {mod}"
  for decl in [`OneSided.Spectral, `OneSided.Mixing, `OneSided.GeometricInputs] do
    if env.contains decl then throwError "Unexpected declaration {decl}"
  logInfo "Atlas import check passed. No Spectral, Mixing, periodic route, PaperLib.Probability or TauCeti."
