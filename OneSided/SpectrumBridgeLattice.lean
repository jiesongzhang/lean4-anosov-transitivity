module

public import OneSided.SpectrumBridgeAutomaticCover
public import OneSided.SpectrumBridgeTorsion
public import OneSided.ProductCoverPeriodic

/-!
# From a finite-index lattice to an affine model

Only the finite-index subgroup is represented in the Lie group.
Finiteness of the torsion classes, the fixed point theorem for lifts,
and reverse orbit matching remove the torsion and spectrum conditions.
-/

@[expose] public section
open Function
namespace OneSided.ProductCover.HasQuantitativePower
open LogCoordinates

variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group.IsNilpotent G]
    {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {f : M ≃ₜ M} {F : X ≃ₜ X}
    (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (hp : IsCoveringMap p) (ho : Surjective p) (hf : Semiconj p F f)
    {θ : deck p ≃* deck p} (ht : ∀ g x, F (g • x) = θ g • F x)
    {N : Subgroup (deck p)} [N.Normal] [N.FiniteIndex]
    (D : MalcevLattice N G) (J : GroupChart W G) (hn : ∀ g, θ g ∈ N ↔ g ∈ N)

include H hb hp hf ht D J

theorem lattice_torsion_free (g : deck p) (hg : IsOfFinOrder g) : g = 1 :=
  H.torsion_free hb hp hf ht (D.finite_torsion_classes J) g hg

include ho hn in
theorem affine_of_lattice :
    ∃ (A : AffineDeck G (deck p)) (R : A.Normalizing), R.φ = θ ∧
      (∀ n : N, ∀ x, A.act n.val x = D.i n * x) ∧
      A.Cocompact ∧ R.Hyperbolic J ∧
      (∃ T : M ≃ₜ A.Space, Semiconj T f R.induced) := by
  have : T2Space G := J.Exp.symm.isEmbedding.t2Space
  have : LocallyCompactSpace G := J.Exp.symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨A,R,hφ,hl,hk,-⟩ :=
    D.realize θ hn J (H.lattice_torsion_free hb hp hf ht D J)
  have act (g x) : F (g • x) = R.φ g • F x := by rw [hφ,ht]
  have hyp := H.automatic_hyperbolic hb hp hf A R J hk act
  exact ⟨A,R,hφ,hl,hk,hyp,H.affine_quotient hb hp ho hf A R J hk hyp act⟩

end OneSided.ProductCover.HasQuantitativePower
