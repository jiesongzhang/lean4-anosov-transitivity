module

public import OneSided.VectorModelLatticeUnique
public import OneSided.VectorModelCharacteristic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Realization from a Malcev lattice

An injective uniform lattice embedding with extensions of lattice
automorphisms suffices. The proof supplies properness, uniqueness of
extensions, offsets for the finite extension, and the affine normalizer
with the prescribed automorphism of the discrete group.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevLattice
open Function Set LogCoordinates

variable {Γ G W : Type*} [Group Γ] {N : Subgroup Γ}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (i : N →* G) (hi : Injective i) (hd : IsDiscrete (i.range : Set G))
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)
    (he : ∀ t : N ≃* N, ∃ F : G ≃ₜ* G, ∀ n, F (i n) = i (t n))
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group.IsNilpotent G] (P : GroupChart W G)

include hi hd in
omit [Group.IsNilpotent G] in
theorem proper_of_discrete [T1Space G] (K : Set G) (hK : IsCompact K) : (i ⁻¹' K).Finite := by
  have : DiscreteTopology i.range := isDiscrete_iff_discreteTopology.mp hd
  have hc : IsClosed (i.range : Set G) := Subgroup.isClosed_of_discreteTopology
  exact Set.Finite.of_injOn (fun n hn => show i n ∈ (i.range : Set G) ∩ K from
    ⟨⟨n,rfl⟩,hn⟩) hi.injOn ((hK.inter_left hc).finite (hd.mono inter_subset_left))

include hi hd hk he P in
theorem of_embedding : ∃ D : MalcevLattice N G, D.i = i := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  choose A hA using he
  exact ⟨⟨i, hi, proper_of_discrete i hi hd, hk, A, hA, P.extensions_unique i hk⟩, rfl⟩

include hi hd hk he P in
/-- A characteristic lattice can be used for every prescribed discrete
automorphism. The normalizing transformation and all affine data are outputs. -/
theorem deck_of_lattice [N.Characteristic] [N.FiniteIndex]
    (ht : ∀ g : Γ, IsOfFinOrder g → g = 1) (θ : Γ ≃* Γ) :
    ∃ (A : AffineDeck G Γ) (R : A.Normalizing), R.φ = θ ∧
      (∀ n : N, ∀ x, A.act n.val x = i n * x) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ y, ∃ g : Γ, ∃ x ∈ K, A.act g x = y) := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  have : LocallyCompactSpace G := P.Exp.symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨D,hD⟩ := of_embedding i hi hd hk he P
  obtain ⟨A,R,hφ,hs,hc,-⟩ := D.realize θ (characteristic_mem N θ) P ht
  exact ⟨A,R,hφ,by rwa [← hD],hc⟩

end OneSided.MalcevLattice
