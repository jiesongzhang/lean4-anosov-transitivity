module

public import OneSided.BundleHolderAlphaAdapted
public import OneSided.LocalAdditionHolder
public import OneSided.MalcevRep

/-!
# Classification from the locally Hölder derivative hypothesis

This version uses a C¹ tangent metric and the associated distance.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem localCharts_alpha : HasLocalCharts I f S U := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨frames,adapt⟩ := A.holder_and_adapted_alpha hf hi p
  exact localCharts_of_holder_frames hf frames adapt

variable [Nontrivial M]
    (rate : stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi)

include rate

theorem classification_criterion_alpha (x : M) :
    Mixing f ∧ (∃ d : ℕ, ∀ y, PolynomialGrowth (FundamentalGroup M y) d) ∧
    ((∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
        Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B) := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := A.localCharts_alpha hf hi
  have h1 : ContMDiff I I 1 f := hf.c1
  have h2 : ContMDiff I I 1 f.symm := (hf.inverse hi).c1
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  obtain ⟨mix,_,gr⟩ := C.analytic_conclusions h hj hl A ha frames smoothLog hd h1 h2 rate
  exact ⟨mix,gr,A.torus_iff_virtually_abelian h1 h2 ha' hs hj' G rate x⟩

theorem paper_classification_alpha (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := A.localCharts_alpha hf hi
  have h1 : ContMDiff I I 1 f := hf.c1
  have h2 : ContMDiff I I 1 f.symm := (hf.inverse hi).c1
  obtain ⟨mix,n,Δ,_,r,hr,hr',⟨D⟩⟩ := C.theoremA h hj hl A ha frames smoothLog hd h1 h2
    growth discreteRepresentation.completion rate
  have he := D.dimension I
  subst n
  exact ⟨mix,Δ,inferInstance,r,hr,hr',⟨D⟩⟩

end OneSided.AnosovSplitting
