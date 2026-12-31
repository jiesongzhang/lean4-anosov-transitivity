module

public import OneSided.UnstableRegularIsometry
public import OneSided.LocalCoordinates

/-!
# The same regular bracket charts are normalized by the ambient Riemannian metric
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
open BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}
    [ConnectedSpace M] [Nontrivial M]
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [FiniteDimensional ℝ W]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [FiniteDimensional ℝ V]
    {J : M → M → E ≃ₗᵢ[ℝ] E}

theorem immersed_power (G : B.HolderChords J) (m : B.HorizontalMetric)
    (hc : B.LocalCoordinates I) (hf : ContMDiff I I 1 f) (h : B.ZeroRate) :
    let _ : MeasurableSpace E := borel E
    ∃ (L : AtlasPower f) (C : Cocycle (⇑f) E) (D : LeafDifferential L.pair.forward C)
      (K : TangentAtlas D) (R : LocalRectangle L.pair.forward L.pair.backward),
      RegularBrackets K R ∧ Immersed I (stableSpace I f) K := by
  let _ := B.nontrivial_horizontal G m
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨O,hO⟩ := G.rotated_frames m (hc.strict hf)
  let B' := B.conjugate O
  let G' := G.conjugate O
  let D := G'.settings (m.conjugate O)
  let F := (hO B'.stable_model.some).some
  let w := D.chords G'
  have h₁₁ : D.derivative.Equation11 :=
    (B'.equation11_iff D.J D.regular).mpr ((B.conjugate_zeroRate O).mpr h)
  have he (x z) : w.v x z = D.differential.coord x z - D.differential.coord x x := by
    change (D.chords G').v x z = (B'.stable_model.some.coord x z).1 -
      (B'.stable_model.some.coord x x).1
    rw [D.chords_apply G',B'.stable_model.some.coord_center]
    simp
  have hh := w.strictHolonomy D.differential he (D.chords_recenter G') D.rect D.lip h₁₁
    (BlockCharts.HolderChords.diagonalControl (H := D.frames) G')
  have hc' (x : M) : ContMDiffAt 𝓘(ℝ,E × V) I 1 (B'.φ x) 0 := by
    let T : E × V →L[ℝ] E × V := (turn V (O x) : E × V →L[ℝ] E × V)
    have hu : ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) (T 0) := by
      rw [map_zero]
      exact (hc.center x).contMDiffAt
    exact hu.comp _ T.contMDiffAt
  exact ⟨D.iterate,D.derivative,D.differential,D.atlas F,D.rect,
    regular_brackets _ hh D.lip h₁₁,immersed (D.atlas F) B'.stable_model.some
      D.iterate.positive (fun _ _ => rfl) hc' G' (m.conjugate O) hc.dimension hf⟩

end OneSided.UnstableRegular

