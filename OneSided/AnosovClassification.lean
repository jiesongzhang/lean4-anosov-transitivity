module

public import OneSided.SpectrumExhaustion
public import OneSided.StableUniform
public import OneSided.SpectrumBridgeAnosov
public import OneSided.ProductCoverAnosov

/-!
# The original derivative criterion and classification in the presence of a nil model

The construction of the model from the product covering is a separate problem.
Here the intrinsic stable conjugacy, the quantitative comparison, the exhaustion
of nonexpanding roots and the abelian reduction are all conclusions.
-/

@[expose] public section

open Function Manifold Bundle MeasureTheory Filter
namespace OneSided
open SpectrumBridge ProductCover

namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

variable [Nontrivial M]
    {Y Γ B K : Type*} [Group Y] [TopologicalSpace Y] [Group Γ] [IsTopologicalGroup Y]
    [LieRing B] [LieAlgebra ℝ B] [TopologicalSpace B] [LieModule.IsNilpotent B B]
    [IsTopologicalAddGroup B] [ContinuousSMul ℝ B] [T2Space B] [FiniteDimensional ℝ B]
    [LieRing K] [LieAlgebra ℝ K] [LieAlgebra ℂ K] [IsScalarTower ℝ ℂ K] [FiniteDimensional ℂ K]
    {D : AffineCover f Y Γ} (J : LogModel D B K) (form : IsRealForm J.ι.toLinearMap)
    {Z : Type*} [Group Z] [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [IsTopologicalGroup Z] [IsIsometricSMul Z Z]
    {L : Z ≃* Z} {μ : Measure Z} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : ModelStable D.L Z) (hL : Semiconj P.incl L D.L)
    (seg : HasSegments Z) (R : LogChart L μ σ)
    (b : RealCoords d →ₗ[ℝ] B) (hb : ∀ v, J.log (P.incl (R.Exp v)) = b v)
    (hdim : Module.finrank ℝ E = d)

include form P hL seg R b hb hdim

theorem classification (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    Mixing f ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ i, ‖σ i‖ = r) ∧
      IsLieAbelian B ∧ (∀ x y : Y, Commute x y) ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  have mix := A.mixing hf hi adapt smooth param G rate
  obtain ⟨a,-⟩ := A.quantitativePower hf hi adapt smooth param G rate
  let e := J.log.trans (Module.finBasis ℝ B).equivFunL.toHomeomorph
  have : LocallyCompactSpace Y := e.isOpenEmbedding.locallyCompactSpace
  let W' := a.pair.forward
  let c := D.stableMap W' P a.positive
  have hc (v : Z) : (c.symm (L v)).pt = f (c.symm v).pt := by
    unfold c
    rw [D.stableMap_symm,D.stableMap_symm,hL _,D.intertwine]
  obtain ⟨r,hr,hl,hs⟩ := A.one_circle hf hi adapt smooth param G W' a.positive
    (D.fixed 1) c hc ((OrbitLeaf.segments W' _).coarse (D.stableMap_uniform W' P a.positive))
    (seg.coarse (D.stableMap_uniform_symm W' P a.positive)) seg R hdim rate
  refine ⟨mix,r,hr,hl,hs,J.of_single_modulus hr hl ?_⟩
  intro z hz
  rcases J.exhaust P hL R b hb a.positive W' form z hz with ⟨i,rfl⟩ | hu
  · exact Or.inl (hs i)
  · exact Or.inr hu

end AnosovSplitting

namespace CenteredFamily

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

include h hj hl A ha hp hd hf hi

variable [Nontrivial M]
    {Y Γ B K : Type*} [Group Y] [TopologicalSpace Y] [Group Γ] [IsTopologicalGroup Y]
    [LieRing B] [LieAlgebra ℝ B] [TopologicalSpace B] [LieModule.IsNilpotent B B]
    [IsTopologicalAddGroup B] [ContinuousSMul ℝ B] [T2Space B] [FiniteDimensional ℝ B]
    [LieRing K] [LieAlgebra ℝ K] [LieAlgebra ℂ K] [IsScalarTower ℝ ℂ K] [FiniteDimensional ℂ K]
    {D : AffineCover f Y Γ} (J : LogModel D B K) (form : IsRealForm J.ι.toLinearMap)
    {Z : Type*} [Group Z] [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [IsTopologicalGroup Z] [IsIsometricSMul Z Z]
    {L : Z ≃* Z} {μ : Measure Z} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : ModelStable D.L Z) (hL : Semiconj P.incl L D.L)
    (seg : HasSegments Z) (R : LogChart L μ σ)
    (b : RealCoords d →ₗ[ℝ] B) (hb : ∀ v, J.log (P.incl (R.Exp v)) = b v)
    (hdim : Module.finrank ℝ E = d)

include form P hL seg R b hb hdim

theorem classification (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    Mixing f ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ i, ‖σ i‖ = r) ∧
      IsLieAbelian B ∧ (∀ x y : Y, Commute x y) ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.classification hf hi ha' hs hj' G J form P hL seg R b hb hdim rate

end CenteredFamily
end OneSided
