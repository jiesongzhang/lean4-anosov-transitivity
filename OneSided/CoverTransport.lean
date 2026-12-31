module

public import OneSided.CoverConjugacy
public import OneSided.ProductCoverDeck
public import OneSided.ProductCoverAnosov

/-!
# Changing the universal cover in the conjugacy theorem

An affine realization can be given for any lift on any locally
path-connected simply connected cover. No metric or action on that
cover other than its natural deck action is part of the input.
-/

@[expose] public section
noncomputable section
open Function Set
namespace OneSided.ProductCover
variable {E Z M : Type*} [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace M]
    {p : E → M} {q : Z → M}

theorem universal_change [SimplyConnectedSpace E] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace Z]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (ho : Surjective q) :
    ∃ T : E ≃ₜ Z, ∀ a, q (T a) = p a := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  obtain ⟨y,he⟩ := ho (p x)
  let P : C(E,M) := ⟨p,hp.continuous⟩
  let Q : C(Z,M) := ⟨q,hq.continuous⟩
  obtain ⟨a,⟨ha,hap⟩,-⟩ := hq.existsUnique_continuousMap_lifts P x y he
  obtain ⟨b,⟨hb,hbp⟩,-⟩ := hp.existsUnique_continuousMap_lifts Q y x he.symm
  change q ∘ a = p at hap
  change p ∘ b = q at hbp
  have hl : b ∘ a = id := hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
    (by rw [← comp_assoc,hbp,hap,comp_id]) x (by rw [comp_apply,ha,hb,id_eq])
  have hr : a ∘ b = id := hq.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
    (by rw [← comp_assoc,hap,hbp,comp_id]) y (by rw [comp_apply,hb,ha,id_eq])
  exact ⟨⟨⟨a,b,congrFun hl,congrFun hr⟩,a.continuous,b.continuous⟩,congrFun hap⟩

variable (T : E ≃ₜ Z) (ht : ∀ x, q (T x) = p x)

omit [TopologicalSpace M] in
theorem change_inverse (ht : ∀ x, q (T x) = p x) (z : Z) : p (T.symm z) = q z := by
  rw [← ht,T.apply_symm_apply]

def moveDeck (ht : ∀ x, q (T x) = p x) (g : deck p) : deck q :=
  ⟨(T.symm.trans g.val).trans T,funext fun z => by
    change q (T (g • T.symm z)) = q z
    rw [ht,deck.proj_smul g,change_inverse T ht]⟩

def transportDeck (ht : ∀ x, q (T x) = p x) : deck p ≃* deck q where
  toFun := moveDeck T ht
  invFun := moveDeck T.symm (change_inverse T ht)
  left_inv g := by
    apply Subtype.ext
    ext x
    change T.symm (T (g.val (T.symm (T x)))) = g.val x
    rw [T.symm_apply_apply,T.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    ext x
    change T (T.symm (g.val (T (T.symm x)))) = g.val x
    rw [T.apply_symm_apply,T.apply_symm_apply]
  map_mul' g k := by
    apply Subtype.ext
    ext x
    change T (g.val (k.val (T.symm x))) = T (g.val (T.symm (T (k.val (T.symm x)))))
    rw [T.symm_apply_apply]

omit [TopologicalSpace M] in
theorem transport_apply (ht : ∀ x, q (T x) = p x) (g : deck p) (x : E) :
    transportDeck T ht g • T x = T (g • x) := by
  change T (g.val (T.symm (T x))) = _
  rw [T.symm_apply_apply]
  rfl

end OneSided.ProductCover

namespace OneSided.OrbitNet
variable {Γ Δ X : Type*} [Group Γ] [Group Δ] [MetricSpace X] [MulAction Δ X]

theorem pull (B : OrbitNet Δ X) (i : Γ ≃* Δ) :
    letI := MulAction.compHom X i.toMonoidHom
    Nonempty (OrbitNet Γ X) := by
  let _ := MulAction.compHom X i.toMonoidHom
  refine ⟨B.o,fun R => (B.finite R).preimage i.injective.injOn,?_⟩
  obtain ⟨R,hR⟩ := B.dense
  refine ⟨R,fun x => ?_⟩
  obtain ⟨d,h⟩ := hR x
  obtain ⟨g,rfl⟩ := i.surjective d
  exact ⟨g,h⟩

theorem pull_isometric [IsIsometricSMul Δ X] (i : Γ ≃* Δ) :
    letI := MulAction.compHom X i.toMonoidHom
    IsIsometricSMul Γ X := by
  let _ := MulAction.compHom X i.toMonoidHom
  exact ⟨fun g => isometry_smul X (i g)⟩

end OneSided.OrbitNet
