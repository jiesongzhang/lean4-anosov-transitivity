module

public import OneSided.SpectrumBridgeGroup
public import OneSided.VectorModelQuotient

/-!
# Classification from the infranilmanifold conclusion

Assume a conjugacy to an affine automorphism on the orbit space of
a discrete torsion-free affine group with finite linear holonomy. The
proof constructs the covering map and the unique fixed origin. There
is no input about the spectrum or the stable subgroup.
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
    (D : AffineDeck Y Γ) (R : D.Normalizing) (J : LogCoordinates.GroupChart B Y)
    (Hq : M ≃ₜ D.Space) (hconj : Semiconj Hq f R.induced)

include J hconj in
/-- The arbitrary affine lift has a unique fixed point, and the
translation group is abelian. -/
theorem classification_of_infranil
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃! x, R.offset * R.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  have : LocallyCompactSpace Y := J.Exp.symm.isOpenEmbedding.locallyCompactSpace
  have : T2Space Y := J.Exp.symm.isEmbedding.t2Space
  exact A.classification_of_nilpotent_lift hf hi adapt smooth param G (R.presentation Hq hconj) J rate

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
    (D : AffineDeck Y Γ) (R : D.Normalizing) (J : LogCoordinates.GroupChart B Y)
    (Hq : M ≃ₜ D.Space) (hconj : Semiconj Hq f R.induced)

include J hconj in
/-- The arbitrary affine lift has a unique fixed point, and the
translation group is abelian. -/
theorem classification_of_infranil
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃! x, R.offset * R.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (Γ ⧸ D.N) r) := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.classification_of_infranil hf hi ha' hs hj' G D R J Hq hconj rate

end CenteredFamily
end OneSided
