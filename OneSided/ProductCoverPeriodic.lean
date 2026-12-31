module

public import OneSided.ProductCoverFixed
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Periodic conjugacy classes in the fundamental group

A lift of a positive iterate has exactly one fixed point. A periodic
conjugacy class would supply a deck transformation commuting with such
a lift, and hence fixing that point.
-/

@[expose] public section
open Function Dynamics Set
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} {f : M ≃ₜ M} {F W : E ≃ₜ E} {θ : deck p ≃* deck p}

theorem HasQuantitativePower.fixed_power (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hp : IsCoveringMap p)
    {k : ℕ} (hk : 0 < k) (hw : Semiconj p W (power f k)) : ∃! z, W z = z := by
  obtain ⟨L,r,hr,Q⟩ := H
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  let x := p e
  let h := Q.continuation hr
  let hs := L.pair.fixed.shadowing
  let Z := Total h hs x
  let q : Z → M := Total.proj
  obtain ⟨ho,hq,hc⟩ := Total.universal h hs x hb
  obtain ⟨T,hT⟩ := universal_change hp hq ho
  let G : Z ≃ₜ Z := (T.symm.trans W).trans T
  have hg (a : E) : G (T a) = T (W a) := by simp [G]
  have hl : Semiconj q G (power f k) := by
    intro z
    obtain ⟨a,rfl⟩ := T.surjective z
    rw [hg]; exact (hT _).trans ((hw _).trans (congrArg (power f k) (hT _).symm))
  obtain ⟨y,hy⟩ := ho (f (q (T e)))
  obtain ⟨V,hV,-⟩ := lift_homeo hq f hy
  obtain ⟨z,hz,hz'⟩ := Total.fixed_power hr Q L.positive rfl hV hk hl
  obtain ⟨w,rfl⟩ := T.surjective z
  refine ⟨w,T.injective ((hg w).symm.trans hz),fun u hu => T.injective (hz' _ ?_)⟩
  exact (hg u).trans (congrArg T hu)

theorem HasQuantitativePower.no_periodic_class (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hp : IsCoveringMap p) (hf : Semiconj p F f)
    (ht : ∀ g x, F (g • x) = θ g • F x)
    {k : ℕ} (hk : 0 < k) (a : deck p) (ha : IsConj a ((θ^(k : ℤ)) a)) :
    a = 1 := by
  obtain ⟨b,hb'⟩ := isConj_iff.mp ha
  let W := (F^(k : ℤ)).trans (b⁻¹).val
  have hw : Semiconj p W (power f k) := by
    intro x
    change p (b⁻¹ • (F^(k : ℤ)) x) = _
    rw [deck.proj_smul b⁻¹,homeomorph_zpow_natCast_eq_iterate]
    exact hf.iterate_right k x
  obtain ⟨z,hz,hz'⟩ := H.fixed_power hb hp hk hw
  apply deck_injective hp z
  change a • z = (1 : deck p) • z
  rw [one_smul]
  apply hz'
  change b⁻¹ • (F^(k : ℤ)) (a • z) = a • z
  have hs (n : ℕ) : (F^(n : ℤ)) (a • z) = (θ^(n : ℤ)) a • (F^(n : ℤ)) z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_comm,homeomorph_zpow_add_apply,homeomorph_zpow_add_apply,
        zpow_add,zpow_one,zpow_one,ih,ht]
      rfl
  rw [hs,← hb',mul_smul,mul_smul,inv_smul_smul]
  exact congrArg (fun y => a • y) hz


theorem HasQuantitativePower.torsion_free (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hp : IsCoveringMap p) (hf : Semiconj p F f)
    (ht : ∀ g x, F (g • x) = θ g • F x)
    (fin : (ConjClasses.mk '' {a : deck p | IsOfFinOrder a}).Finite)
    (a : deck p) (ha : IsOfFinOrder a) : a = 1 := by
  let S := ConjClasses.mk '' {a : deck p | IsOfFinOrder a}
  have hS (n : ℕ) : ConjClasses.mk ((θ^(n : ℤ)) a) ∈ S := by
    refine ⟨_,?_,rfl⟩
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,he,map_one]⟩
  let w (n : ℕ) : S := ⟨_,hS n⟩
  let _ : Finite S := fin
  have step (m n : ℕ) (hm : m < n) (he : w m = w n) : a = 1 := by
    have hc : IsConj ((θ^(m : ℤ)) a) ((θ^(n : ℤ)) a) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val he)
    have ht' : (θ^(m : ℤ)) a = 1 := by
      apply H.no_periodic_class hb hp hf ht (show 0 < n-m by omega)
      have hj : (θ^((n-m : ℕ) : ℤ)) ((θ^(m : ℤ)) a) = (θ^(n : ℤ)) a := by
        change ((θ^((n-m : ℕ) : ℤ)) * θ^(m : ℤ)) a = _
        rw [← zpow_add,Nat.cast_sub hm.le,sub_add_cancel]
      rwa [hj]
    exact (θ^(m : ℤ)).injective (ht'.trans (map_one _).symm)
  by_contra hn
  apply not_injective_infinite_finite w
  intro m n he
  exact le_antisymm (not_lt.mp (fun h => hn (step _ _ h he.symm)))
    (not_lt.mp (fun h => hn (step _ _ h he)))

end OneSided.ProductCover
