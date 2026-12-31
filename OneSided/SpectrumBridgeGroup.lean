module

public import OneSided.SpectrumBridgeClassification
public import OneSided.VectorModelNilpotent

/-!
# Group-level classification with an uncentered affine lift

The starting data on the model consist of a nilpotent group with C¹
multiplication in one-parameter coordinates and an affine lift of the
dynamics. The origin, the spectral properties, and the torus quotient
are all conclusions.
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
    {Y Γ B : Type*} [Group Y] [TopologicalSpace Y] [Group Γ] [IsTopologicalGroup Y]
    [Group.IsNilpotent Y] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (D : AffineLift f Y Γ) (J : LogCoordinates.GroupChart B Y)

include J in
/-- The arbitrary affine lift has a unique fixed point, and the
translation group is abelian. -/
theorem classification_of_nilpotent_lift
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃! x, D.offset * D.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  let _ := J.lieRing
  let _ := J.lieAlgebra
  have : LieModule.IsNilpotent B B := J.lie_nilpotent
  obtain ⟨hfix, hm, -, r, hr, hr', -, -, hc, ht⟩ :=
    A.classification_of_affine_lift hf hi adapt smooth param G D J.toExponential rate
  exact ⟨hfix, hm, hc, r, hr, hr', ht⟩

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
    {Y Γ B : Type*} [Group Y] [TopologicalSpace Y] [Group Γ] [IsTopologicalGroup Y]
    [Group.IsNilpotent Y] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (D : AffineLift f Y Γ) (J : LogCoordinates.GroupChart B Y)

include J in
/-- The arbitrary affine lift has a unique fixed point, and the
translation group is abelian. -/
theorem classification_of_nilpotent_lift
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃! x, D.offset * D.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.classification_of_nilpotent_lift hf hi ha' hs hj' G D J rate

end CenteredFamily
end OneSided
