module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

/-!
# Finite dominance and the two possible extensions of a face

For each row we rank a finite set of vertices, breaking ties. A set of
vertices dominates if no vertex is strictly better than all the row
minima in their respective rows. This is the finite combinatorial step
in our proof of the simplex covering lemma. We use the dominance method
of Scarf and Petri–Voorneveld.
-/

@[expose] public section

open Function Finset
open scoped Classical
namespace OneSided.SpectrumBridge.Dominance

variable {I T R : Type*}

/-- If a finite map loses just one element in taking its image, the
same image is obtained by deleting either of exactly two elements. -/
theorem two_deletions (s : Finset I) (f : I → T) (h : #(s.image f) + 1 = #s) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ k ∈ s, (s.erase k).image f = s.image f ↔ k = i ∨ k = j := by
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_image_lt
    (show #(s.image f) < #s by omega)
  have hd (u v : I) (hv : v ∈ s) (hne : v ≠ u) (heq : f v = f u) :
      (s.erase u).image f = s.image f := by
    refine Subset.antisymm (image_mono f (erase_subset _ _)) ?_
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    by_cases e : w = u
    · subst w
      exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hne,hv⟩,heq⟩
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨e,hw⟩)
  refine ⟨i,hi,j,hj,hij,fun k hk => ⟨fun he' => ?_,?_⟩⟩
  · have hin : Set.InjOn f ↑(s.erase k) := by
      rw [← card_image_iff,he',card_erase_of_mem hk]
      omega
    by_contra! hne
    exact hij (hin (mem_erase.mpr ⟨hne.1.symm,hi⟩) (mem_erase.mpr ⟨hne.2.symm,hj⟩) he)
  · rintro (rfl|rfl)
    · exact hd _ _ hj hij.symm he.symm
    · exact hd _ _ hi hij he

variable [LinearOrder R] (v : I → T → R)

/-- A vertex cannot beat the row minima simultaneously. -/
def Dominates (Y : Finset T) : Prop :=
  ∀ z, ∃ i, ∀ y ∈ Y, v i z ≤ v i y

/-- A choice of row minima of a nonempty face. -/
def Minima (Y : Finset T) (f : I → T) : Prop :=
  ∀ i, f i ∈ Y ∧ ∀ y ∈ Y, v i (f i) ≤ v i y

/-- A candidate improving all but the indicated row. -/
def Better (f : I → T) (i : I) (x : T) : Prop :=
  ∀ j, j ≠ i → v j (f j) < v j x

/-- The best available improvement in the remaining row. -/
def Pivot (f : I → T) (i : I) (x : T) : Prop :=
  Better v f i x ∧ ∀ z, Better v f i z → v i z ≤ v i x

variable {v} {Y : Finset T} {f : I → T}

theorem minima_exist (v : I → T → R) (h : Y.Nonempty) : ∃ f, Minima v Y f := by
  choose f hf hb using fun i => Finset.exists_min_image Y (v i) h
  exact ⟨f,fun i => ⟨hf i,hb i⟩⟩

variable [Fintype I] (hv : ∀ i, Injective (v i))

include hv in
theorem rows_cover (h : Dominates v Y) (hf : Minima v Y f) : univ.image f = Y := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hf i).1
  · intro hx
    obtain ⟨i,hi⟩ := h x
    exact mem_image.mpr ⟨i,mem_univ _,hv i (le_antisymm ((hf i).2 x hx) (hi _ (hf i).1))⟩

include hv in
/-- Each full extension is the unique pivot at one of the rows whose
removal preserves the image of the minima. -/
theorem extension_iff (h : Dominates v Y) (hf : Minima v Y f)
    (hc : #Y + 1 = #(@univ I _)) {x : T} (hx : x ∉ Y) :
    Dominates v (insert x Y) ↔
      ∃ i, (univ.erase i).image f = Y ∧ Pivot v f i x := by
  constructor
  · intro h'
    obtain ⟨g,hg⟩ := minima_exist v (insert_nonempty x Y)
    have he := rows_cover hv h' hg
    have hg' : Injective g := by
      apply Set.injOn_univ.mp
      rw [← coe_univ]
      apply injOn_of_card_image_eq (s := univ)
      rw [he,card_insert_of_notMem hx,hc]
    obtain ⟨i,_,hi⟩ := mem_image.mp (he.symm ▸ mem_insert_self x Y : x ∈ univ.image g)
    have hall (j) (hj : j ≠ i) : f j = g j ∧ v j (f j) < v j x := by
      have hne : g j ≠ x := fun h => hj (hg' (h.trans hi.symm))
      have hy := (mem_insert.mp (hg j).1).resolve_left hne
      have eq := hv j (le_antisymm ((hf j).2 _ hy)
        ((hg j).2 _ (mem_insert_of_mem (hf j).1)))
      refine ⟨eq,?_⟩
      rw [eq]
      exact lt_of_le_of_ne ((hg j).2 _ (mem_insert_self _ _)) (fun hz => hne (hv j hz))
    refine ⟨i,?_,fun j hj => (hall j hj).2,fun z hz => ?_⟩
    · apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp hy
        exact (hf j).1
      · rw [card_image_of_injOn,card_erase_of_mem (mem_univ _)]
        · omega
        · intro a ha b hb heq
          rw [(hall _ (mem_erase.mp ha).1).1,(hall _ (mem_erase.mp hb).1).1] at heq
          exact hg' heq
    · obtain ⟨j,hj⟩ := h' z
      have e : j = i := by
        by_contra hne
        exact (hz j hne).not_ge (hj _ (mem_insert_of_mem (hf j).1))
      subst j
      exact hj _ (mem_insert_self _ _)
  · rintro ⟨i,_,hp⟩ z
    by_cases hz : Better v f i z
    · obtain ⟨j,hj⟩ := h z
      have e : j = i := by
        by_contra hne
        exact (hz j hne).not_ge (hj _ (hf j).1)
      subst j
      refine ⟨i,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact hp.2 z hz
      · exact hj _ hy
    · unfold Better at hz
      push Not at hz
      obtain ⟨j,hne,hz⟩ := hz
      refine ⟨j,fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl|hy
      · exact hz.trans (hp.1 j hne).le
      · exact hz.trans ((hf j).2 _ hy)

theorem pivot_exists [Fintype T] {i : I} (he : (univ.erase i).image f = Y)
    (hb : ∃ t, Better v f i t) : ∃ x, x ∉ Y ∧ Pivot v f i x := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨x,hx,hm⟩ := exists_max_image (univ.filter (Better v f i)) (v i)
    ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  refine ⟨x,?_,(mem_filter.mp hx).2,fun z hz => hm z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  rw [← he]
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (lt_irrefl _) ((mem_filter.mp hx).2 j (mem_erase.mp hj).1)

omit [Fintype I]

include hv in
theorem pivot_unique {i : I} {x y : T} (hx : Pivot v f i x) (hy : Pivot v f i y) :
    x = y := hv i (le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1))

theorem pivot_distinct (h : Dominates v Y) (hf : Minima v Y f)
    {i j : I} {x y : T} (hi : Pivot v f i x) (hj : Pivot v f j y) (hne : i ≠ j) :
    x ≠ y := by
  rintro rfl
  obtain ⟨k,hk⟩ := h x
  by_cases he : k = i
  · exact (hj.1 k (he ▸ hne)).not_ge (hk _ (hf k).1)
  exact (hi.1 k he).not_ge (hk _ (hf k).1)

end OneSided.SpectrumBridge.Dominance
