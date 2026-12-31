module

public import OneSided.VectorModelCocycle
public import OneSided.VectorModelQuotient

/-!
# Extending a uniform lattice to the whole discrete group

The corrected offsets give an affine action whose restriction to the
normal subgroup is the given lattice of translations. Finitely many
cosets preserve properness. Torsion freeness and the lattice injection
separate offsets at the origin.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevLattice
open Function Set Filter Topology

variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {N : Subgroup Γ} [N.Normal] (D : MalcevLattice N G)
    {a : Γ → G} (ha : D.Offsets a) (hc : D.Exact a)

include hc in
theorem at_one : a 1 = 1 := by
  have h := hc 1 1
  rw [D.α_one, one_mul] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

include ha hc in
theorem at_sub (n : N) : a n.val = D.i n := by
  simpa only [mul_one, D.at_one hc] using ha n 1

variable [IsTopologicalGroup G]

theorem at_element (a : Γ → G) (g : Γ) (x : G) :
    a g * D.linear a g x = D.α g x * a g := by
  rw [D.linear_apply]
  group

include hc in
theorem action_law (g h : Γ) (x : G) : a (g*h) * D.linear a (g*h) x =
    a g * D.linear a g (a h * D.linear a h x) := by
  rw [D.at_element, D.at_element, D.at_element, D.α_mul, map_mul, mul_assoc, hc]

include ha in
theorem linear_coset (n : N) (g : Γ) : D.linear a (n.val*g) = D.linear a g := by
  ext x
  rw [D.linear_apply, D.linear_apply, ha, D.α_mul, D.α_sub]
  group

variable [N.FiniteIndex]

include ha in
theorem finite_linear : (range (fun g => (D.linear a g).toHomeomorph)).Finite := by
  apply (finite_range (fun q : Γ ⧸ N => (D.linear a (rep N q)).toHomeomorph)).subset
  rintro _ ⟨g,rfl⟩
  let q := QuotientGroup.mk' N g
  obtain ⟨n, hn⟩ := cosets (show QuotientGroup.mk' N g = QuotientGroup.mk' N (rep N q)
    from (rep_eq _).symm)
  exact ⟨q, by simp only [hn, D.linear_coset ha]⟩

include ha in
theorem offsets_proper (K : Set G) (hK : IsCompact K) : (a ⁻¹' K).Finite := by
  let U (q : Γ ⧸ N) := D.i ⁻¹' ((fun x => x * (a (rep N q))⁻¹) '' K)
  have hu (q : Γ ⧸ N) : (U q).Finite :=
    D.proper _ (hK.image (continuous_id.mul continuous_const))
  apply (finite_iUnion (fun q => (hu q).image (fun n : N => n.val * rep N q))).subset
  intro g hg
  let q := QuotientGroup.mk' N g
  obtain ⟨n, hn⟩ := cosets (show QuotientGroup.mk' N g = QuotientGroup.mk' N (rep N q)
    from (rep_eq _).symm)
  refine mem_iUnion.mpr ⟨q,n,?_,hn.symm⟩
  exact ⟨a g,hg,by rw [hn, ha]; exact mul_inv_cancel_right _ _⟩

variable (ht : ∀ g : Γ, IsOfFinOrder g → g = 1)
include ha hc ht in
omit [IsTopologicalGroup G] in
theorem offsets_free (g : Γ) (h : a g = 1) : g = 1 := by
  have hpow (k : ℕ) : a (g^k) = 1 := by
    induction k with
    | zero => rw [pow_zero, D.at_one hc]
    | succ k ih => rw [pow_succ, ← hc, h, map_one, one_mul, ih]
  let n : N := ⟨g^N.index, N.pow_index_mem g⟩
  have he : D.i n = D.i 1 := by rw [← D.at_sub ha hc, map_one]; exact hpow _
  exact ht g (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨N.index, Subgroup.index_pos, congrArg Subtype.val (D.injective he)⟩)

variable [LocallyCompactSpace G] [T2Space G]

include ha hc ht in
theorem isolated : ∃ U ∈ 𝓝 (1 : G), ∀ g, a g ∈ U → g = 1 := by
  obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : G)
  let S := a '' (a ⁻¹' K)
  have hs : S.Finite := (D.offsets_proper ha K hK).image a
  have ho : (S \ {1})ᶜ ∈ 𝓝 (1 : G) :=
    hs.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  refine ⟨K ∩ (S \ {1})ᶜ, inter_mem h1 ho, fun g hg => D.offsets_free ha hc ht g ?_⟩
  exact by_contra fun h => hg.2 ⟨⟨g,hg.1,rfl⟩,h⟩

/-- The affine group arising from the finite extension of the lattice. -/
def deck (ha : D.Offsets a) (hc : D.Exact a) (ht : ∀ g : Γ, IsOfFinOrder g → g = 1) :
    AffineDeck G Γ where
  a := a
  B := D.linear a
  mul := D.action_law hc
  finite := D.finite_linear ha
  isolated := by
    obtain ⟨U,hU,h⟩ := D.isolated ha hc ht
    exact ⟨U,hU,fun g _ => h g⟩
  torsion_free := ht

theorem deck_act (g : Γ) (x : G) : (D.deck ha hc ht).act g x = D.α g x * a g :=
  D.at_element a g x

theorem deck_sub (n : N) (x : G) : (D.deck ha hc ht).act n.val x = D.i n * x := by
  rw [D.deck_act, D.α_sub, D.at_sub ha hc]
  group

theorem compact_reps :
    ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ g : Γ, ∃ x ∈ K, (D.deck ha hc ht).act g x = y := by
  obtain ⟨K,hK,h⟩ := D.compact
  refine ⟨K,hK,fun y => ?_⟩
  obtain ⟨n,x,hx,he⟩ := h y
  exact ⟨n.val,x,hx,by rw [D.deck_sub,he]⟩

end OneSided.MalcevLattice
