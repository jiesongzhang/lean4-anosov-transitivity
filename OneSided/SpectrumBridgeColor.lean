module

public import OneSided.SpectrumBridgeBoundary
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Dominating tuples for a coloring of a finite sample of a simplex

In each row prefer smaller values of the designated coordinate. The
samples include every vertex of the simplex. A fully colored cell must
then use only genuine samples, since the sample at a missing color would
violate dominance.
-/

@[expose] public section

open Function Finset Sum
open scoped Classical
namespace OneSided.SpectrumBridge.Dominance

variable {I T : Type*} [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]

theorem colored_tuple (p : T → I → ℝ) (c : T → I)
    (hb : ∀ t i, 0 ≤ p t i ∧ p t i ≤ 1) (hc : ∀ t, 0 < p t (c t))
    (he : ∀ i, ∃ t, ∀ j, j ≠ i → p t j = 0) :
    ∃ q : I → T, (∀ i, c (q i) = i) ∧ ∀ t, ∃ i, ∀ j, p (q j) i ≤ p t i := by
  let w (i : I) : T ⊕ I → ℝ :=
    Sum.elim (fun t => -p t i) (fun j => if j = i then -2 else 1)
  let a := Fintype.equivFin (T ⊕ I)
  let v (i : I) (x : T ⊕ I) := toLex (w i x, a x)
  have hv (i) : Injective (v i) := by
    intro x y hxy
    exact a.injective (congrArg (fun z => (ofLex z).2) hxy)
  have lo (i t) : v i (inr i) < v i (inl t) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change (if i = i then (-2:ℝ) else 1) < -p t i
    rw [ite_eq_left rfl]
    exact neg_lt_neg ((hb t i).2.trans_lt one_lt_two)
  have hi (i j) (hne : i ≠ j) (t) : v i (inl t) < v i (inr j) := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    change -p t i < (if j = i then (-2:ℝ) else 1)
    rw [ite_eq_right hne.symm]
    exact (neg_nonpos.mpr (hb t i).1).trans_lt zero_lt_one
  have hle (i t u) (h : v i (inl t) ≤ v i (inl u)) : p u i ≤ p t i :=
    neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ h)
  obtain ⟨b⟩ := ‹Nonempty I›
  obtain ⟨X,hX,hcol⟩ := fully_colored hv lo hi c b
  have hd := (mem_cells.mp hX).1
  have haux (t : T) : ∃ i, inr i ∉ X ∧ ∀ u, inl u ∈ X → p u i ≤ p t i := by
    obtain ⟨i,h⟩ := hd (inl t)
    exact ⟨i,fun h' => (lo _ _).not_ge (h _ h'),fun u hu => hle i t u (h _ hu)⟩
  have ht (i : I) (h : inr i ∉ X) : ∃ t, inl t ∈ X ∧ c t = i := by
    obtain ⟨x,hx,heq⟩ := mem_image.mp (show i ∈ X.image (paint c) by rw [hcol]; exact mem_univ _)
    rcases x with t|j
    · exact ⟨t,hx,heq⟩
    · change j = i at heq
      subst j
      exact (h hx).elim
  have hreal (i : I) : inr i ∉ X := by
    intro hx
    obtain ⟨t,hzero⟩ := he i
    obtain ⟨j,hj,hj'⟩ := haux t
    obtain ⟨u,hu,huc⟩ := ht j hj
    have hji : j ≠ i := by rintro rfl; exact hj hx
    have hu' := hc u
    rw [huc] at hu'
    exact hu'.not_ge ((hj' _ hu).trans_eq (hzero _ hji))
  choose q hq hq' using fun i => ht i (hreal i)
  refine ⟨q,hq',fun t => ?_⟩
  obtain ⟨i,_,hi'⟩ := haux t
  exact ⟨i,fun j => hi' _ (hq j)⟩

end OneSided.SpectrumBridge.Dominance
