module

public import OneSided.GroupInputs
public import OneSided.DeckClassification
public import OneSided.ProductCoverFundamental

/-!
# From the quantitative product to the torus classification

The only two group-theoretic assumptions here are defined in GroupInputs.
In particular no representation, torsion assumption, semiconjugacy,
or spectral hypothesis on an algebraic model is supplied.
-/

@[expose] public section
open Manifold Bundle Function
namespace OneSided
open ProductCover

def HasTorusModel {X : Type} [TopologicalSpace X] (f : X → X) : Prop :=
  ∃ (d : ℕ) (H : Type) (_ : Group H) (r : ℝ), 0 < r ∧ r < 1 ∧
    Nonempty (TorusClassification f d H r)

theorem ProductCover.HasQuantitativePower.infranil
    {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (growth : GrowthTheorem) (completion : CompletionTheorem) :
    ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y)
      (_ : Group.IsNilpotent Y) (m : ℕ) (J : LogCoordinates.GroupChart (RealCoords m) Y)
      (Γ : Type) (_ : Group Γ) (B : AffineDeck Y Γ) (R : B.Normalizing),
      R.Hyperbolic J ∧ ∃ T : M ≃ₜ B.Space, Semiconj T f R.induced := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨E,_,p,ho,hc,hsc,hl,_,_,_,_,⟨F,hF⟩,_⟩ := H.shadow_cover hb x
  obtain ⟨d,hd⟩ := H.growth hb
  have gr : PolynomialGrowth (deck p) d := (hd x).transfer (fundamental_deck hc ho x)
  have : Group.FG (deck p) := gr.1
  obtain ⟨N,hn,hfi,hfg,hnil⟩ := MalcevLattice.characteristic_of_virtual (growth _ _ gr)
  obtain ⟨Y,gy,ty,topY,nilY,m,J,i,fin,disc,co⟩ := completion N
  have hi' := H.finite_kernel hb hc hF (deckAut_apply hF) i fin J
  obtain ⟨D,-⟩ := MalcevLattice.of_uniform J i hi' disc co
  obtain ⟨B,R,_,_,_,hyp,T,hT⟩ := H.affine_of_lattice hb hc ho hF (deckAut_apply hF) D J
    (MalcevLattice.characteristic_mem N _)
  exact ⟨Y,gy,ty,topY,nilY,m,J,deck p,inferInstance,B,R,hyp,T,hT⟩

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

theorem classification_of_group_theorems (growth : GrowthTheorem) (completion : CompletionTheorem)
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    Mixing f ∧ HasTorusModel f := by
  have H := A.quantitativePower hf hi adapt smooth param G rate
  obtain ⟨Y,gy,ty,topY,nilY,m,J,Γ,gΓ,B,R,_,T,hT⟩ :=
    H.infranil (basis_of_model I) growth completion
  obtain ⟨_,mix,_,r,hr,hr',model⟩ :=
    A.classification_of_infranil hf hi adapt smooth param G B R J T hT rate
  exact ⟨mix,Module.finrank ℝ (RealCoords m),Γ ⧸ B.N,inferInstance,r,hr,hr',model⟩

end AnosovSplitting
end OneSided
