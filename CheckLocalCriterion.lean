import OneSided.CenteredTransitivity
import Lean

/- This file is intentionally independent of mixing, classification,
closing, periodic detection and the converse via absence of repellers. -/

open OneSided Filter Function Manifold Bundle Set
open scoped Topology

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi in
example (rate : Tendsto (fun n : ℕ => Real.log (⨆ x,
    FiberCocycle.condition (stableSpace.restriction (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero) n x)) / n) atTop (𝓝 0)) :
    ∀ V W : Set M, IsOpen V → V.Nonempty → IsOpen W → W.Nonempty →
      ∃ n : ℕ, ∃ x ∈ V, f^[n] x ∈ W :=
  transitive_iff.mp (C.transitive h hj hl A ha hp hd hf hi rate)

#print axioms CenteredFamily.transitive
#print axioms CenteredFamily.transitive_of_line
#print axioms AnosovSplitting.transitive
#print axioms AnosovSplitting.unstable_eq
#print axioms AnosovSplitting.eventual_transitive
#print axioms AnosovSplitting.stable_eq
#print axioms FrameAtlas.Adapted.transitive
#print axioms BlockCharts.transitive_of_local_charts
#print axioms BlockCharts.transitive_of_riemannian
#print axioms BlockCharts.transitive_of_stable_line

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`OneSided.Spectral, `OneSided.DirectMixing, `OneSided.BlockMixing,
    `OneSided.Closing, `OneSided.CrossClosing, `OneSided.Detection, `OneSided.FromSplitting,
    `OneSided.Scope, `OneSided.ConservativeMixing, `PaperLib.Probability, `TauCeti]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "Unexpected local transitivity import {mod}"
  logInfo "Tangent-space proof uses no mixing, closing, scope converse or periodic route."
