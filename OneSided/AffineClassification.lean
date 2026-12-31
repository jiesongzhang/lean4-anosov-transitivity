module

public import OneSided.AffineNormalizer
public import OneSided.TorusClassification
public import OneSided.VectorModelLattice

/-!
# Passing from the abelian group cover to the standard finite quotient

All coordinates used for the real spectrum are also used for the projection,
the affine action and the time-one lift. In particular, the classification
does not introduce an unrelated real operator with the desired spectrum.
-/

@[expose] public section
noncomputable section
open Function Topology Module
namespace OneSided.AffineCover
variable {G X Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PreconnectedSpace G] [TopologicalSpace X] [Group Γ]
  {f : X ≃ₜ X} (D : AffineCover f G Γ)

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : VectorLog G V)

omit [PreconnectedSpace G] [IsTopologicalGroup G] in
theorem translation_log (g : Γ) (hg : g ∈ D.N) (v : V) :
    U.affine (D.a g) (D.B g) v = U.log (D.a g) + v := by
  obtain ⟨x,rfl⟩ := U.log.surjective v
  rw [U.affine_log,(D.mem_N g).mp hg,U.map_mul]

def vector : VectorDeck D.N (U.lattice D.lattice) where
  act g := U.affine (D.a g) (D.B g)
  one v := by
    obtain ⟨x,rfl⟩ := U.log.surjective v
    rw [U.affine_log]
    exact congrArg U.log (D.one_act x)
  mul g h v := by
    obtain ⟨x,rfl⟩ := U.log.surjective v
    rw [U.affine_log,U.affine_log,U.affine_log,D.mul]
  free g v he := by
    obtain ⟨x,rfl⟩ := U.log.surjective v
    rw [U.affine_log] at he
    exact D.free g x (U.log.injective he)
  translation g hg := ⟨U.log (D.a g),(U.log_mem_lattice _ _).mpr
    ((D.mem_lattice _).mpr ⟨g,hg,rfl⟩),D.translation_log U g hg⟩
  realize v hv := by
    obtain ⟨x,hx,rfl⟩ := (U.mem_lattice _).mp hv
    obtain ⟨g,hg,rfl⟩ := (D.mem_lattice _).mp hx
    exact ⟨g,hg,D.translation_log U g hg⟩

theorem act_log (g : Γ) (x : G) : (D.vector U).act g (U.log x) = U.log (D.act g x) :=
  U.affine_log _ _ _

theorem vector_fibres (x y : V) :
    (D.p ∘ U.log.symm) x = (D.p ∘ U.log.symm) y ↔ ∃ g, (D.vector U).act g y = x := by
  obtain ⟨x,rfl⟩ := U.log.surjective x
  obtain ⟨y,rfl⟩ := U.log.surjective y
  rw [comp_apply,comp_apply,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply,D.fibres]
  apply exists_congr
  intro g
  rw [D.act_log,U.log.injective.eq_iff]
  rfl

theorem vector_normalizes (g : Γ) (v : V) :
    U.linear D.L ((D.vector U).act g v) = (D.vector U).act (D.θ g) (U.linear D.L v) := by
  obtain ⟨x,rfl⟩ := U.log.surjective v
  rw [D.act_log,U.linear_log,U.linear_log,D.act_log,D.conjugate]

omit [PreconnectedSpace G] [IsTopologicalGroup G] in
theorem vector_intertwine (v : V) :
    (D.p ∘ U.log.symm) (U.linear D.L v) = f ((D.p ∘ U.log.symm) v) := by
  obtain ⟨x,rfl⟩ := U.log.surjective v
  rw [comp_apply,comp_apply,U.linear_log,Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply,D.intertwine]

end Coordinates

section Spectrum

variable {V M : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    [ContinuousSMul ℝ V] [T2Space V] [IsTopologicalAddGroup V] [FiniteDimensional ℝ V]
    [AddCommGroup M] [Module ℝ M] [Module ℂ M] [IsScalarTower ℝ ℂ M]

omit [PreconnectedSpace G] in
/-- Once the logarithm has been proved additive, the remaining hypotheses
concern the spectrum in a faithful intertwining complex representation. -/
theorem classification_of_log [CompactSpace X] (U : VectorLog G V)
    (ι : V →ₗ[ℝ] M) (hi : Injective ι) (A : End ℂ M)
    (hA : ∀ x, ι (U.log (D.L x)) = A (ι (U.log x))) {r : ℝ} (hr : r < 1)
    (hspec : ∀ z, A.HasEigenvalue z → ‖z‖ = r ∨ 1 < ‖z‖) :
    Nonempty (TorusClassification f (finrank ℝ V) (Γ ⧸ D.N) r) := by
  have : ConnectedSpace G := U.coordinates.log.connectedSpace_iff.mpr inferInstance
  have : LocallyCompactSpace G := U.coordinates.log.isOpenEmbedding.locallyCompactSpace
  obtain ⟨e,he⟩ := U.exists_standard_coordinates D.lattice D.discrete D.cocompact
  let W := U.trans e
  have hW (x : G) : W.log x = e (U.log x) := rfl
  have hΛ (v : RealCoords (finrank ℝ V)) : v ∈ W.lattice D.lattice ↔ IntegerPoint v := by
    obtain ⟨x,rfl⟩ := W.log.surjective v
    rw [W.log_mem_lattice,← U.log_mem_lattice,he,hW]
    rfl
  let j := ι.comp e.symm.toLinearEquiv.toLinearMap
  have hj (x : G) : j (W.log x) = ι (U.log x) := by
    change ι (e.symm (e (U.log x))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have inter (v : RealCoords (finrank ℝ V)) : j (W.linear D.L v) = A (j v) := by
    obtain ⟨x,rfl⟩ := W.log.surjective v
    rw [W.linear_log,hj,hj,hA]
  obtain ⟨hh,hs⟩ := lift_spectrum (W.linear D.L).toLinearEquiv.toLinearMap j
    (hi.comp e.symm.injective) A inter hr hspec
  have := D.finiteIndex
  exact (D.vector W).classification ((D.covering.isQuotientMap D.onto).comp
    W.log.symm.isQuotientMap) (D.vector_fibres W) hΛ (W.linear D.L) D.θ D.normalizes_kernel
    (D.vector_normalizes W) (D.vector_intertwine W) hh hs

end Spectrum
end OneSided.AffineCover
