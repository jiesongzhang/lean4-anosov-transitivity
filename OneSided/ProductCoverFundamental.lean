module

public import OneSided.ProductCoverPeriodic

/-!
# Global tracking and the action on the fundamental group

The source space and its metric are constructed from the analytic
criterion. The torsion criterion on the fundamental group requires
only finiteness of the set of conjugacy classes of finite-order elements.
-/

@[expose] public section
open Function Set
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {f : M ≃ₜ M}

theorem HasQuantitativePower.shadow_cover (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (x : M) :
    ∃ (E : Type) (_ : MetricSpace E) (p : E → M),
      Surjective p ∧ IsCoveringMap p ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
      ProperSpace E ∧ HasSegments E ∧ IsIsometricSMul (deck p) E ∧
      Nonempty (OrbitNet (deck p) E) ∧ (∃ F : E ≃ₜ E, Semiconj p F f) ∧
      ∀ F : E ≃ₜ E, Semiconj p F f → BoundedProduct F ∧ BoundedExpansive F ∧ GlobalShadow F := by
  obtain ⟨L,r,hr,Q⟩ := H
  let h := Q.continuation hr
  let hs := L.pair.fixed.shadowing
  obtain ⟨ho,hp,hc,hpr,hseg,hn,F,_,hf,-⟩ := Total.deck_data hb hr Q L.positive (f := f) rfl h hs x
  refine ⟨Total h hs x,inferInstance,Total.proj,ho,hp,hc,inferInstance,hpr,hseg,
    inferInstance,hn,⟨F,hf⟩,fun W hw => ?_⟩
  have prod := Total.bounded_product hr Q L.positive rfl hw
  exact ⟨prod,prod.expansive,Total.global_shadow hr Q L.positive rfl hw⟩

theorem finite_order_map {Γ Δ : Type*} [Group Γ] [Group Δ]
    (e : Γ ≃* Δ) {a : Γ} (ha : IsOfFinOrder a) : IsOfFinOrder (e a) := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,he,map_one]⟩

theorem HasQuantitativePower.fundamental_torsion_free (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (x : M)
    (fin : (ConjClasses.mk '' {a : FundamentalGroup M x | IsOfFinOrder a}).Finite)
    (a : FundamentalGroup M x) (ha : IsOfFinOrder a) : a = 1 := by
  obtain ⟨E,_,p,ho,hp,hc,hl,_,_,_,_,⟨F,hf⟩,_⟩ := H.shadow_cover hb x
  let T := fundamental_deck hp ho x
  have ht : (ConjClasses.mk '' {a : deck p | IsOfFinOrder a}).Finite := by
    apply (fin.image (ConjClasses.map T.toMonoidHom)).subset
    rintro _ ⟨b,hb',rfl⟩
    refine ⟨ConjClasses.mk (T.symm b),⟨_,finite_order_map T.symm hb',rfl⟩,?_⟩
    exact congrArg ConjClasses.mk (T.apply_symm_apply b)
  have he := H.torsion_free hb hp hf (deckAut_apply hf) ht (T a) (finite_order_map T ha)
  exact T.injective (he.trans (map_one _).symm)

end OneSided.ProductCover
