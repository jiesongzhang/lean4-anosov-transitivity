module

public import OneSided.SpectrumBridgeFaces
public import Mathlib.Data.Fintype.Sum

/-!
# A fully colored dominant cell

Adjoin one auxiliary vertex per color. It ranks below every original
vertex in its own row and above every original vertex in every other
row. Among the facets missing a fixed color there is then a unique
boundary facet. Its single extension gives odd parity.
-/

@[expose] public section

open Function Finset Sum
open scoped Classical
noncomputable section
namespace OneSided.SpectrumBridge.Dominance

variable {I T R : Type*} [LinearOrder R]

def paint (c : T → I) : T ⊕ I → I := Sum.elim c id

def boundary (T : Type*) [Fintype I] (b : I) : Finset (T ⊕ I) :=
  (univ.erase b).image inr

variable {v : I → T ⊕ I → R} (hv : ∀ i, Injective (v i))
    (lo : ∀ i t, v i (inr i) < v i (inl t))
    (hi : ∀ i j, i ≠ j → ∀ t, v i (inl t) < v i (inr j))
    [Fintype I] (c : T → I) (b : I)

theorem mem_boundary {x : T ⊕ I} :
    x ∈ boundary T b ↔ ∃ i, i ≠ b ∧ inr i = x := by
  rw [boundary,mem_image]
  simp only [mem_erase,mem_univ,and_true]

theorem boundary_card : #(boundary T b) + 1 = #(@univ I _) := by
  rw [boundary,card_image_of_injective _ Sum.inr_injective,card_erase_add_one (mem_univ b)]

theorem boundary_colors : (boundary T b).image (paint c) = univ.erase b := by
  rw [boundary,image_image]
  exact image_id

variable [Nonempty T]

omit [Fintype I] in
include lo hi in
theorem lowest (i : I) (z : T ⊕ I) : v i (inr i) ≤ v i z := by
  rcases z with t|j
  · exact (lo _ _).le
  by_cases e : i = j
  · rw [e]
  obtain ⟨t⟩ := ‹Nonempty T›
  exact (lo _ t).le.trans (hi _ _ e t).le

omit [Fintype I] in
include lo in
theorem original_vertex {X : Finset (T ⊕ I)} (h : Dominates v X) :
    ∃ i, inr i ∉ X := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨i,hi⟩ := h (inl t)
  exact ⟨i,fun h' => (lo _ _).not_ge (hi _ h')⟩

include lo hi in
theorem boundary_dom : Dominates v (boundary T b) := by
  rintro (t|i)
  · refine ⟨b,fun y hy => ?_⟩
    obtain ⟨j,hj,rfl⟩ := (mem_boundary b).mp hy
    exact (hi b j hj.symm t).le
  · exact ⟨i,fun y _ => lowest lo hi _ _⟩

variable [Fintype T]

include lo hi in
theorem boundary_face : boundary T b ∈ faces v (paint c) b :=
  mem_faces.mpr ⟨boundary_dom lo hi b,boundary_card b,boundary_colors c b⟩

include lo hi hv in
theorem boundary_extensions : #(extensions v (boundary T b)) = 1 := by
  let : DecidableEq (T ⊕ I) := Classical.typeDecidableEq _
  obtain ⟨t,_,ht⟩ := exists_max_image univ (fun t => v b (inl t)) univ_nonempty
  apply card_eq_one.mpr
  refine ⟨insert (inl t) (boundary T b),?_⟩
  ext X
  rw [mem_extensions_iff (boundary_card b),mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl,h⟩
    rcases x with u|i
    · obtain ⟨i,hi⟩ := h (inl t)
      have e : i = b := by
        by_contra he
        exact (lo _ _).not_ge (hi _ (mem_insert_of_mem ((mem_boundary b).mpr ⟨i,he,rfl⟩)))
      subst i
      have he := hv b (le_antisymm (ht u (mem_univ _)) (hi _ (mem_insert_self _ _)))
      rw [he]
      rfl
    · have ei : i = b := by
        by_contra hne
        exact hx ((mem_boundary b).mpr ⟨_,hne,rfl⟩)
      subst i
      obtain ⟨j,hj⟩ := original_vertex lo h
      by_cases he : j = b
      · exact (hj (mem_insert.mpr (Or.inl (by rw [he])))).elim
      exact (hj (mem_insert_of_mem ((mem_boundary b).mpr ⟨j,he,rfl⟩))).elim
  · rintro rfl
    refine ⟨inl t,by simp [mem_boundary],rfl,?_⟩
    rintro (u|i)
    · refine ⟨b,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact ht _ (mem_univ _)
      obtain ⟨j,hj,rfl⟩ := (mem_boundary b).mp hy
      exact (hi _ _ hj.symm _).le
    · exact ⟨i,fun y _ => lowest lo hi _ _⟩

omit [Nonempty T] in
theorem nonboundary_original {Y : Finset (T ⊕ I)} (hY : Y ∈ faces v (paint c) b)
    (hn : Y ≠ boundary T b) : ∃ t, inl t ∈ Y := by
  by_contra! h
  apply hn
  obtain ⟨_,hcard,hcol⟩ := mem_faces.mp hY
  apply eq_of_subset_of_card_le
  · rintro (t|i) hy
    · exact (h t hy).elim
    have he : paint c (inr i) ∈ Y.image (paint c) := mem_image_of_mem _ hy
    rw [hcol] at he
    exact (mem_boundary b).mpr ⟨i,(mem_erase.mp he).1,rfl⟩
  · have := boundary_card (T := T) b
    omega

include hv lo hi b in
/-- The distinguished boundary facet has odd incidence, all others
have even incidence. Thus some cell has all colors. -/
theorem fully_colored : ∃ X ∈ cells v, X.image (paint c) = univ := by
  by_contra! h
  have he : Even (∑ X ∈ cells v, #(facets v (paint c) b X)) := by
    rw [even_sum_iff_even_card_odd,filter_eq_empty_iff.mpr]
    · simp
    · exact fun X hX h' => Nat.not_even_iff_odd.mpr h' (facets_even b hX (h X hX))
  rw [double_count, even_sum_iff_even_card_odd] at he
  have ho : (faces v (paint c) b).filter (fun Y => Odd #(extensions v Y)) =
      {boundary T b} := by
    ext Y
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hY,hodd⟩
      by_contra hn
      obtain ⟨t,ht⟩ := nonboundary_original c b hY hn
      obtain ⟨hd,hcard,_⟩ := mem_faces.mp hY
      have h2 := extensions_two hv hd hcard ⟨_,ht⟩ (fun i =>
        ⟨inr i,fun j hne => ⟨inl t,ht,hi j i hne t⟩⟩)
      rw [h2] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) even_two
    · rintro rfl
      exact ⟨boundary_face lo hi c b,by rw [boundary_extensions hv lo hi b]; exact odd_one⟩
  rw [ho,card_singleton] at he
  exact (Nat.not_even_iff_odd.mpr odd_one) he

end OneSided.SpectrumBridge.Dominance
