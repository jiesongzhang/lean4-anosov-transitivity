module

public import OneSided.NilTorsion
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.OrderIsoNat

/-!
# A central cyclic induction for finitely generated torsion-free nilpotent groups

In each nontrivial quotient start with a nontrivial central element. Enlarge its
cyclic subgroup by the finite torsion of the quotient. Transfer embeds this
enlargement back into the original cyclic group. This simultaneously gives
cyclicity and centrality, while the next quotient is torsion-free.
-/

public section
namespace OneSided

open Subgroup
open scoped IsMulCommutative

theorem fg_subgroups_quotient {G : Type*} [Group G]
    (hall : ∀ H : Subgroup G, Group.FG H) (N : Subgroup G) [N.Normal] :
    ∀ B : Subgroup (G ⧸ N), Group.FG B := by
  intro B
  let q := QuotientGroup.mk' N
  have := hall (B.comap q)
  let φ : B.comap q →* B := (q.comp (B.comap q).subtype).codRestrict B (fun z ↦ z.property)
  apply Group.fg_of_surjective (f := φ)
  intro z
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N z.val
  exact ⟨⟨x, show q x ∈ B from hx.symm ▸ z.property⟩, Subtype.ext hx⟩

private theorem subgroup_acc {G : Type*} [Group G] (hall : ∀ H : Subgroup G, Group.FG H) :
    WellFoundedGT (Subgroup G) := by
  apply wellFoundedGT_iff_monotone_chain_condition.mpr
  intro a
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (hall (⨆ n, a n))
  have he : ∀ x ∈ S, ∃ n, x ∈ a n := by
    intro x hx
    exact (Subgroup.mem_iSup_of_directed a.monotone.directed_le).mp
      (hS ▸ Subgroup.subset_closure hx)
  choose! n hn using he
  obtain ⟨k, hk⟩ := (hfin.image n).bddAbove
  have hle : (⨆ n, a n) ≤ a k := by
    rw [← hS, Subgroup.closure_le]
    exact fun x hx ↦ a.monotone (hk (Set.mem_image_of_mem _ hx)) (hn x hx)
  exact ⟨k, fun m hm ↦ le_antisymm (a.monotone hm) ((le_iSup a m).trans hle)⟩

private theorem cyclic_central_step {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    [Nontrivial G] (hall : ∀ H : Subgroup G, Group.FG H)
    (ht : ∀ x : G, IsOfFinOrder x → x = 1) :
    ∃ x : G, x ≠ 1 ∧ x ∈ center G ∧ ∀ y : G, ∀ n : ℕ, n ≠ 0 →
      y ^ n ∈ zpowers x → y ∈ zpowers x := by
  obtain ⟨a, ha, ha1⟩ := (center G).bot_or_exists_ne_one.resolve_left
    (Group.IsNilpotent.center_ne_bot G)
  let C := zpowers a
  have hC : C ≤ center G := zpowers_le.mpr ha
  have : C.Normal := Subgroup.normal_of_le_center hC
  let q := QuotientGroup.mk' C
  obtain ⟨T, hT, hfin, htf⟩ := nil_torsion_quotient (fg_subgroups_quotient hall C)
  let D := T.comap q
  have : D.Normal := inferInstanceAs (T.comap q).Normal
  have hCD : C ≤ D := by
    intro z hz
    change q z ∈ T
    rw [show q z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
    exact T.one_mem
  let φ : D →* T := (q.comp D.subtype).codRestrict T (fun z ↦ z.property)
  let K := φ.ker
  have hKC : ∀ z : D, z ∈ K → (z : G) ∈ C := fun z hz ↦
    (QuotientGroup.eq_one_iff z.val).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hz))
  have hK : K ≤ center D := fun z hz ↦ mem_center_iff.mpr fun y ↦
    Subtype.ext (mem_center_iff.mp (hC (hKC z hz)) y)
  have : K.FiniteIndex := inferInstanceAs φ.ker.FiniteIndex
  let ψ : K →* C := (D.subtype.comp K.subtype).codRestrict C (fun z ↦ hKC z z.property)
  let τ := MonoidHom.transfer ψ
  have hτ (z : D) : (τ z : G) = (z : G) ^ K.index := by
    dsimp only [τ]
    rw [MonoidHom.transfer_eq_pow ψ z (fun k g hg ↦ by
      rw [← mul_right_inj, ← (hK hg).comm, mul_inv_cancel_right])]
    exact Subgroup.coe_pow D z K.index
  have hinj : Function.Injective τ := by
    refine (injective_iff_map_eq_one τ).mpr fun z hz ↦ Subtype.ext (ht z ?_)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨K.index, Nat.pos_of_ne_zero K.index_ne_zero,
      by rw [← hτ, hz, Subgroup.coe_one]⟩
  have hc : D ≤ center G := by
    intro z hz
    apply mem_center_iff.mpr
    intro g
    let y : D := ⟨z, hz⟩
    have he : MulAut.conjNormal g y = y := by
      apply hinj
      apply Subtype.ext
      rw [hτ, hτ, ← Subgroup.coe_pow, ← map_pow, MulAut.conjNormal_apply,
        Subgroup.coe_pow, ← hτ, mem_center_iff.mp (hC (τ y).property) g, mul_inv_cancel_right]
    have he' := congrArg Subtype.val he
    change g * z * g⁻¹ = z at he'
    exact mul_inv_eq_iff_eq_mul.mp he'
  have : IsCyclic D := isCyclic_of_injective τ hinj
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := D)
  have hD : zpowers (x : G) = D := by
    refine le_antisymm (zpowers_le.mpr x.property) fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := hx ⟨z, hz⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  refine ⟨x, fun he ↦ ha1 ?_, hc x.property, ?_⟩
  · have h : a ∈ D := hCD (mem_zpowers a)
    rw [← hD, he, zpowers_eq_bot.mpr rfl] at h
    exact h
  · intro y n hn
    rw [hD]
    intro hy
    have hp : (QuotientGroup.mk' T (q y)) ^ n = 1 := by
      rw [← map_pow, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hy
    exact (QuotientGroup.eq_one_iff (q y)).mp
      (htf _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hp⟩))

/-- Induction along a series with central infinite cyclic steps. The step
supplies a representative and a unique exponent modulo the preceding subgroup. -/
theorem nil_cyclic_induction {Γ : Type*} [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]
    (hall : ∀ H : Subgroup Γ, Group.FG H)
    (ht : ∀ x : Γ, IsOfFinOrder x → x = 1)
    (P : Subgroup Γ → Prop) (h0 : P ⊥)
    (hs : ∀ (H K : Subgroup Γ) (_ : H.Normal) (_ : K.Normal), P H → ∀ x : Γ,
      (∀ g : Γ, g * x * g⁻¹ * x⁻¹ ∈ H) →
      (∀ n : ℤ, x ^ n ∈ H → n = 0) →
      (∀ y, y ∈ K ↔ ∃ h ∈ H, ∃ n : ℤ, h * x ^ n = y) → P K) : P ⊤ := by
  let S : Set (Subgroup Γ) := {H | H.Normal ∧ P H ∧
    ∀ y : Γ, ∀ n : ℕ, n ≠ 0 → y ^ n ∈ H → y ∈ H}
  have hb : (⊥ : Subgroup Γ) ∈ S := by
    refine ⟨inferInstance, h0, fun y n hn hy ↦ ?_⟩
    exact ht y (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hy⟩)
  obtain ⟨H, ⟨hH, hP, hiso⟩, hmax⟩ := (subgroup_acc hall).exists_maximal S ⟨_, hb⟩
  let q := QuotientGroup.mk' H
  have hq (a : Γ) : q a = 1 ↔ a ∈ H := QuotientGroup.eq_one_iff a
  by_cases htop : H = ⊤
  · exact htop ▸ hP
  have : Nontrivial (Γ ⧸ H) := by
    by_contra! ht'
    exact htop (eq_top_iff.mpr fun x _ ↦ (hq x).mp (Subsingleton.elim _ _))
  have htf (z : Γ ⧸ H) (hz : IsOfFinOrder z) : z = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H z
    obtain ⟨n, hn, he⟩ := hz.exists_pow_eq_one
    apply (hq a).mpr
    exact hiso a n hn.ne' ((hq _).mp (by rw [map_pow]; exact he))
  obtain ⟨b, hb1, hc, hi⟩ := cyclic_central_step (fg_subgroups_quotient hall H) htf
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective H b
  change q x = b at hx
  have : (zpowers b).Normal := Subgroup.normal_of_le_center (zpowers_le.mpr hc)
  let K := (zpowers b).comap q
  have hK : K.Normal := inferInstanceAs ((zpowers b).comap q).Normal
  have hle : H ≤ K := by
    intro y hy
    change q y ∈ zpowers b
    rw [(hq _).mpr hy]
    exact one_mem _
  have hk : P K := by
    refine hs H K hH hK hP x ?_ ?_ ?_
    · intro g
      apply (hq _).mp
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx, mem_center_iff.mp hc (q g),
        mul_inv_cancel_right, mul_inv_cancel]
    · intro n hn
      by_contra hne
      apply hb1
      apply htf
      exact isOfFinOrder_iff_zpow_eq_one.mpr
        ⟨n, hne, by rw [← hx, ← map_zpow]; exact (hq _).mpr hn⟩
    · intro y
      change q y ∈ zpowers b ↔ _
      constructor
      · rintro ⟨n, hn⟩
        change b ^ n = q y at hn
        refine ⟨y * (x ^ n)⁻¹, (hq _).mp ?_, n, inv_mul_cancel_right _ _⟩
        rw [map_mul, map_inv, map_zpow, hx, hn, mul_inv_cancel]
      · rintro ⟨a, ha, n, rfl⟩
        exact ⟨n, by rw [map_mul, (hq _).mpr ha, one_mul, map_zpow, hx]⟩
  have hks : K ∈ S := by
    refine ⟨hK, hk, fun y n hn hy ↦ hi (q y) n hn ?_⟩
    rw [← map_pow]
    exact hy
  have hxK : x ∈ K := by
    change q x ∈ zpowers b
    rw [hx]
    exact mem_zpowers _
  exact (hb1 (hx.symm.trans ((hq _).mpr ((hmax hks hle) hxK)))).elim

end OneSided
