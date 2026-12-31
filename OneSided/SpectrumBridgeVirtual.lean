module

public import OneSided.SpectrumBridgeFree
public import OneSided.SpectrumBridgeLattice
public import OneSided.FundamentalGrowth
public import OneSided.ProductCoverFundamental

/-!
# Virtually abelian fundamental groups without completion hypotheses

The finite-index commutative subgroup may have torsion and need not be
normal. Generation, the characteristic lattice, its real completion,
the deck action, and the conjugacy are all obtained in the proof.
-/

@[expose] public section
open Function
namespace OneSided
open SpectrumBridge.Integer ProductCover

theorem ProductCover.HasQuantitativePower.virtually_abelian
    {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {f : M ≃ₜ M} (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (x : M) (A : Subgroup (FundamentalGroup M x)) [A.FiniteIndex] [IsMulCommutative A] :
    ∃ (Γ : Type) (_ : Group Γ) (d : ℕ) (D : AffineDeck (Multiplicative (RealCoords d)) Γ)
      (R : D.Normalizing), R.Hyperbolic (chart d) ∧
      ∃ T : M ≃ₜ D.Space, Semiconj T f R.induced := by
  obtain ⟨E,_,p,ho,hp,hc,hl,_,_,_,_,⟨F,hf⟩,_⟩ := H.shadow_cover hb x
  let φ := fundamental_deck hp ho x
  obtain ⟨_,hg⟩ := H.growth hb
  have : Group.FG (FundamentalGroup M x) := (hg x).1
  have : Group.FG (deck p) := Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective
  let B := A.comap φ.symm.toMonoidHom
  have : IsMulCommutative B := IsMulCommutative.of_comm fun a b => by
    apply Subtype.ext
    apply φ.symm.injective
    rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
    exact congrArg Subtype.val (mul_comm' (⟨_,a.property⟩ : A) (⟨_,b.property⟩ : A))
  obtain ⟨N,hN,hn,d,⟨e⟩⟩ := free_core B
  obtain ⟨D,R,_,_,_,hyp,T,hT⟩ := H.affine_of_lattice hb hp ho hf (deckAut_apply hf)
    (model e) (chart d) (MalcevLattice.characteristic_mem N _)
  exact ⟨deck p,inferInstance,d,D,R,hyp,T,hT⟩

end OneSided
