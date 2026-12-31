module

public import OneSided.TheoremA
public import OneSided.DiscreteRepresentation
public import OneSided.SpectrumBridgeCriterion
public import OneSided.TorusProjection

/-!
# Paper-facing statements, with all remaining inputs exposed

The existence of local charts is a separate geometric condition. It
does not assert any global dynamical conclusion. The comparison with
virtual abelianness needs no group theorem.
-/

@[expose] public section
open Manifold Bundle Function Filter Topology
namespace OneSided

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- The local coordinate construction that must still be derived from
the smooth manifold, metric, and hyperbolicity hypotheses. -/
def HasLocalCharts (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    (f : M ≃ₜ M) (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∃ (T E V : Type) (_ : MetricSpace T) (_ : CompactSpace T)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (C : CenteredFamily M T E V) (log : ∀ x : M, M → TangentSpace I x),
    C.Smooth I ∧ C.JointParam I ∧ C.CommonLog I log ∧ C.Adapted I S U ∧
    AnosovSplitting.HolderFrames S U E V ∧ AnosovSplitting.SmoothLog I log ∧
    C.RegularRow I log f

namespace AnosovSplitting

variable [CompactSpace M] [ConnectedSpace M] [Nontrivial M] [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (localCharts : HasLocalCharts I f S U)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi localCharts rate

theorem classification_criterion (x : M) :
    Mixing f ∧ (∃ d : ℕ, ∀ y, PolynomialGrowth (FundamentalGroup M y) d) ∧
    ((∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
        Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B) := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := localCharts
  have h1 : ContMDiff I I 1 f := hf.of_le (by norm_num)
  have h2 : ContMDiff I I 1 f.symm := hi.of_le (by norm_num)
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  obtain ⟨mix,_,gr⟩ := C.analytic_conclusions h hj hl A ha frames smoothLog hd h1 h2 rate
  exact ⟨mix,gr,A.torus_iff_virtually_abelian h1 h2 ha' hs hj' G rate x⟩

theorem paper_classification (growth : GrowthTheorem) (discrete : DiscreteRepresentationTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := localCharts
  have h1 : ContMDiff I I 1 f := hf.of_le (by norm_num)
  have h2 : ContMDiff I I 1 f.symm := hi.of_le (by norm_num)
  obtain ⟨mix,n,Δ,_,r,hr,hr',⟨D⟩⟩ := C.theoremA h hj hl A ha frames smoothLog hd h1 h2
    growth discrete.completion rate
  have he := D.dimension I
  subst n
  exact ⟨mix,Δ,inferInstance,r,hr,hr',⟨D⟩⟩

end AnosovSplitting
end OneSided
