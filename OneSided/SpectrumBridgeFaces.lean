module

public import OneSided.SpectrumBridgePivot
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Counting dominant cells and their distinguished facets

We count inclusions from each side. A dominant cell missing a color has
either zero or two distinguished facets. A dominated facet with a free
candidate for each row lies in exactly two cells.
-/

@[expose] public section

open Function Finset
open scoped Classical
noncomputable section
namespace OneSided.SpectrumBridge.Dominance

variable {I T R : Type*} [LinearOrder R] [Fintype I] [Fintype T]
    (v : I → T → R) (c : T → I) (b : I)

def cells : Finset (Finset T) := univ.filter fun X => Dominates v X ∧ #X = #(@univ I _)

def faces : Finset (Finset T) := univ.filter fun Y =>
  Dominates v Y ∧ #Y + 1 = #(@univ I _) ∧ Y.image c = univ.erase b

def extensions (Y : Finset T) := (cells v).filter (Y ⊆ ·)

def facets (X : Finset T) := (faces v c b).filter (· ⊆ X)

variable {v c b} {X Y : Finset T}

theorem mem_cells : X ∈ cells v ↔ Dominates v X ∧ #X = #(@univ I _) := by
  rw [cells,mem_filter,and_iff_right (mem_univ _)]

theorem mem_faces : Y ∈ faces v c b ↔
    Dominates v Y ∧ #Y + 1 = #(@univ I _) ∧ Y.image c = univ.erase b := by
  rw [faces,mem_filter,and_iff_right (mem_univ _)]

theorem mem_extensions : X ∈ extensions v Y ↔ X ∈ cells v ∧ Y ⊆ X := mem_filter

theorem mem_facets : Y ∈ facets v c b X ↔ Y ∈ faces v c b ∧ Y ⊆ X := mem_filter

theorem mem_extensions_iff (hY : #Y + 1 = #(@univ I _)) :
    X ∈ extensions v Y ↔ ∃ x ∉ Y, X = insert x Y ∧ Dominates v (insert x Y) := by
  rw [mem_extensions,mem_cells]
  constructor
  · rintro ⟨⟨hd,hc⟩,hs⟩
    obtain ⟨x,hx,rfl⟩ := exists_eq_insert_iff.mpr ⟨hs,hY.trans hc.symm⟩
    exact ⟨x,hx,rfl,hd⟩
  · rintro ⟨x,hx,rfl,hd⟩
    exact ⟨⟨hd,(card_insert_of_notMem hx).trans hY⟩,subset_insert _ _⟩

theorem extensions_two (hv : ∀ i, Injective (v i)) (hd : Dominates v Y)
    (hc : #Y + 1 = #(@univ I _)) (hY : Y.Nonempty)
    (h : ∀ i, ∃ t, ∀ j, j ≠ i → ∃ y ∈ Y, v j y < v j t) :
    #(extensions v Y) = 2 := by
  obtain ⟨f,hf⟩ := minima_exist v hY
  have he := rows_cover hv hd hf
  have hp (i) : ∃ t, Better v f i t := by
    obtain ⟨t,ht⟩ := h i
    refine ⟨t,fun j hj => ?_⟩
    obtain ⟨y,hy,hlt⟩ := ht j hj
    exact ((hf j).2 _ hy).trans_lt hlt
  obtain ⟨i,_,j,_,hne,hij⟩ := two_deletions univ f (by rwa [he])
  rw [he] at hij
  have hi := (hij i (mem_univ _)).mpr (Or.inl rfl)
  have hj := (hij j (mem_univ _)).mpr (Or.inr rfl)
  obtain ⟨x,hx,hu⟩ := pivot_exists hi (hp i)
  obtain ⟨y,hy,hw⟩ := pivot_exists hj (hp j)
  have hxy : insert x Y ≠ insert y Y :=
    fun h' => pivot_distinct hd hf hu hw hne ((insert_inj hx).mp h')
  have ht : extensions v Y = {insert x Y, insert y Y} := by
    ext X
    rw [mem_extensions_iff hc,mem_insert,mem_singleton]
    constructor
    · rintro ⟨z,hz,rfl,hz'⟩
      obtain ⟨k,hk,hk'⟩ := (extension_iff hv hd hf hc hz).mp hz'
      rcases (hij k (mem_univ _)).mp hk with rfl|rfl
      · exact Or.inl (by rw [pivot_unique hv hk' hu])
      · exact Or.inr (by rw [pivot_unique hv hk' hw])
    · rintro (rfl|rfl)
      · exact ⟨x,hx,rfl,(extension_iff hv hd hf hc hx).mpr ⟨i,hi,hu⟩⟩
      · exact ⟨y,hy,rfl,(extension_iff hv hd hf hc hy).mpr ⟨j,hj,hw⟩⟩
  rw [ht]
  simp [hxy]

theorem facets_even (b : I) (hX : X ∈ cells v) (h : X.image c ≠ univ) :
    Even #(facets v c b X) := by
  obtain ⟨hd,hc⟩ := mem_cells.mp hX
  rcases (facets v c b X).eq_empty_or_nonempty with hem|⟨Y,hY⟩
  · simp [hem]
  obtain ⟨hY,hsub⟩ := mem_facets.mp hY
  obtain ⟨_,hYc,hYe⟩ := mem_faces.mp hY
  have hcol : X.image c = univ.erase b := by
    apply Subset.antisymm _ (hYe ▸ image_mono c hsub)
    intro i hi
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rintro rfl
    apply h
    apply eq_univ_of_forall
    intro j
    by_cases hj : j = i
    · exact hj ▸ hi
    · exact image_mono c hsub (by rw [hYe]; exact mem_erase.mpr ⟨hj,mem_univ _⟩)
  obtain ⟨i,hi,j,hj,hne,hij⟩ := two_deletions X c (by
    rw [hcol,card_erase_add_one (mem_univ b),hc])
  have hdel (k) (hk : k ∈ X) : X.erase k ∈ facets v c b X ↔ k = i ∨ k = j := by
    rw [mem_facets,mem_faces,← hij k hk,hcol]
    have hs := erase_subset k X
    refine ⟨fun h' => h'.1.2.2, fun he => ⟨⟨?_,?_,he⟩,hs⟩⟩
    · intro z
      obtain ⟨r,hr⟩ := hd z
      exact ⟨r,fun y hy => hr y (hs hy)⟩
    · rw [card_erase_add_one hk,hc]
  have heq : facets v c b X = {X.erase i,X.erase j} := by
    ext Z
    rw [mem_insert,mem_singleton]
    constructor
    · intro hz
      obtain ⟨hZ,hs⟩ := mem_facets.mp hz
      obtain ⟨k,hk,he⟩ := exists_eq_insert_iff.mpr ⟨hs,(mem_faces.mp hZ).2.1.trans hc.symm⟩
      have hk' : k ∈ X := he ▸ mem_insert_self _ _
      have he' : X.erase k = Z := by rw [← he,erase_insert hk]
      rw [← he'] at hz ⊢
      rcases (hdel _ hk').mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact (hdel i hi).mpr (Or.inl rfl)
      · exact (hdel j hj).mpr (Or.inr rfl)
  have hdif : X.erase i ≠ X.erase j := fun H => hne ((X.erase_inj hi).mp H)
  rw [heq]
  simp [hdif]

theorem double_count (v : I → T → R) (c : T → I) (b : I) :
    ∑ X ∈ cells v, #(facets v c b X) = ∑ Y ∈ faces v c b, #(extensions v Y) := by
  simp only [facets,extensions,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

end OneSided.SpectrumBridge.Dominance
