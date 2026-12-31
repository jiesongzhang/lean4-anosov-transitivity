module

public import OneSided.AffineCover

/-!
# Normalization from uniqueness of covering lifts

Every automorphism of the group cover descending to a homeomorphism
permutes deck transformations by conjugation. Its action on the
translation subgroup follows by evaluating at the group identity.
-/

@[expose] public section
noncomputable section
open Function
namespace OneSided.AffineCover

variable {G X Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PreconnectedSpace G] [TopologicalSpace X] [Group Γ]
  {f : X ≃ₜ X} (D : AffineCover f G Γ)

/-- Choose a deck transformation at a single point, then use uniqueness. -/
theorem conjugate_exists (E : G ≃ₜ* G) (he : ∀ x y, D.p x = D.p y → D.p (E x) = D.p (E y))
    (g : Γ) : ∃ k, ∀ x, E (D.act g x) = D.act k (E x) := by
  obtain ⟨k,hk⟩ := (D.fibres _ _).mp (he _ _ (D.p_act g 1))
  have e : E ∘ D.act g = D.act k ∘ E := by
    apply D.covering.eq_of_comp_eq (E.toHomeomorph.continuous.comp (D.continuous_act g))
      ((D.continuous_act k).comp E.toHomeomorph.continuous) _ 1 hk.symm
    exact funext fun x => (he _ _ (D.p_act g x)).trans (D.p_act k (E x)).symm
  exact ⟨k,congrFun e⟩

omit [PreconnectedSpace G] [IsTopologicalGroup G] in
theorem equiv_fibres (x y : G) : D.p (D.L x) = D.p (D.L y) ↔ D.p x = D.p y := by
  rw [D.intertwine,D.intertwine, f.injective.eq_iff]

theorem normalizes : ∃ θ : Γ ≃* Γ, ∀ g x, D.L (D.act g x) = D.act (θ g) (D.L x) := by
  choose k hk using D.conjugate_exists D.L (fun x y => (D.equiv_fibres x y).mpr)
  have hback (x y : G) (h : D.p x = D.p y) : D.p (D.L.symm x) = D.p (D.L.symm y) := by
    rwa [← D.equiv_fibres,ContinuousMulEquiv.apply_symm_apply,
      ContinuousMulEquiv.apply_symm_apply]
  choose r hr using D.conjugate_exists D.L.symm hback
  have hm (g h : Γ) : k (g * h) = k g * k h := by
    apply D.cancel (x := D.L 1)
    rw [← hk,D.mul_act,hk,hk,D.mul_act]
  have hinv (g : Γ) (x : G) : D.act (r g) x = D.L.symm (D.act g (D.L x)) := by
    rw [hr,ContinuousMulEquiv.symm_apply_apply]
  have l (g : Γ) : r (k g) = g := by
    apply D.cancel (x := 1)
    rw [hinv,← hk,ContinuousMulEquiv.symm_apply_apply]
  have u (g : Γ) : k (r g) = g := by
    apply D.cancel (x := D.L 1)
    rw [← hk,hinv,ContinuousMulEquiv.apply_symm_apply]
  exact ⟨{ toFun := k, invFun := r, left_inv := l, right_inv := u, map_mul' := hm }, hk⟩

def θ : Γ ≃* Γ := D.normalizes.choose

theorem conjugate (g : Γ) (x : G) : D.L (D.act g x) = D.act (D.θ g) (D.L x) :=
  D.normalizes.choose_spec g x

theorem conjugate_offset (g : Γ) : D.L (D.a g) = D.a (D.θ g) := by
  simpa only [act,map_one,mul_one] using D.conjugate g 1

theorem conjugate_part (g : Γ) (x : G) :
    D.L (D.B g x) = D.B (D.θ g) (D.L x) := by
  have h := D.conjugate g x
  rw [act,act,map_mul,D.conjugate_offset] at h
  exact mul_left_cancel h

theorem normalizes_kernel (g : Γ) : D.θ g ∈ D.N ↔ g ∈ D.N := by
  rw [D.mem_N,D.mem_N]
  constructor
  · intro h x
    exact D.L.injective ((D.conjugate_part g x).trans (h _))
  · intro h x
    obtain ⟨y,rfl⟩ := D.L.surjective x
    rw [← D.conjugate_part,h]

theorem normalizes_lattice (x : G) : D.L x ∈ D.lattice ↔ x ∈ D.lattice := by
  rw [D.mem_lattice,D.mem_lattice]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨g,rfl⟩ := D.θ.surjective k
    exact ⟨g,(D.normalizes_kernel g).mp hk,D.L.injective ((D.conjugate_offset g).trans he)⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨D.θ g,(D.normalizes_kernel g).mpr hg,(D.conjugate_offset g).symm⟩

theorem inv_mem (x : G) (h : x ∈ D.lattice) : D.L.symm x ∈ D.lattice := by
  rwa [← D.normalizes_lattice,ContinuousMulEquiv.apply_symm_apply]

end OneSided.AffineCover
