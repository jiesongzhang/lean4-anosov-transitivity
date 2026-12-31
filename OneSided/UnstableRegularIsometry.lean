module

public import OneSided.UnstableRegularAmbient
public import OneSided.RiemannianRate

/-!
# The centered derivative identifies the leaf model with the actual stable tangent space
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
open BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {N : ℕ} {B : BlockCharts f E V} {C : Cocycle (⇑f) E}
    {A : PathAtlas (power f N)} {D : LeafDifferential A C}
    (K : TangentAtlas D)
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [FiniteDimensional ℝ W]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [FiniteDimensional ℝ V]
    {J : M → M → E ≃ₗᵢ[ℝ] E}
open Module

/-- Smoothness of each normalized parametrization in the ambient
manifold, with its actual differential at the center expressed as an
isometry onto the indicated tangent subspace. -/
def Immersed (I : ModelWithCorners ℝ W H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (S : ∀ x : M, Submodule ℝ (TangentSpace I x)) (K : TangentAtlas D) : Prop :=
  ∀ x (z : OrbitLeaf A x),
    ContMDiffOn 𝓘(ℝ,E) I 1 (plaque K z) (K.chart x z).source ∧
      ∃ e : E ≃ₗᵢ[ℝ] S z.pt, ∀ v : E,
        tangentSpaceCast I (plaque K z 0) z.pt (mfderiv 𝓘(ℝ,E) I (plaque K z) 0 v) =
          (e v : TangentSpace I z.pt)

theorem immersed (P : B.StableModel) (hN : 0 < N)
    (hd : ∀ x y, D.coord x y = (P.coord x y).1)
    (hc : ∀ x : M, ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0)
    (G : B.HolderChords J) (m : B.HorizontalMetric)
    (hdim : finrank ℝ E + finrank ℝ V = finrank ℝ W)
    (hf : ContMDiff I I 1 f) : Immersed I (stableSpace I f) K := by
  have hc' := fun x => (hc x).mdifferentiableAt one_ne_zero
  obtain ⟨_,_,hb⟩ := B.tangent_lower hc' ((G.settings m).uniform_horizontal G)
  have hm := B.horizontal_norm hc' m
  exact fun x z => ⟨plaque_smooth K P hN hd hc z,
    B.stableCoordinates (hf.mdifferentiable one_ne_zero) hc' hm
      (B.tangent_surj hdim hb) hb z.pt,
    fun v => centered_tangent K P hN hd hc z v⟩

end OneSided.UnstableRegular
