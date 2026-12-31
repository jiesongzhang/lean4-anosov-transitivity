module

public import OneSided.SpectrumBridgeColor
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A closed covering lemma on a simplex

For every finite sample the dominance lemma gives one point of each
color. Compactness gives a tuple satisfying the same inequalities for
every point of the simplex. The componentwise maximum of the tuple,
normalized to have sum one, then forces all the points to coincide.
-/

@[expose] public section

open Function Set
open scoped Classical

namespace OneSided.SpectrumBridge

/-- Barycentric weights, viewed as a subset of the finite product. -/
def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

namespace simplex

variable {I : Type*} [Fintype I]

theorem bounds {x : I → ℝ} (h : x ∈ simplex I) (i : I) : 0 ≤ x i ∧ x i ≤ 1 :=
  ⟨h.1 _,(Finset.single_le_sum (s := Finset.univ) (f := x)
    (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2⟩

theorem compact (I : Type*) [Fintype I] : IsCompact (simplex I) := by
  apply (isCompact_univ_pi (fun _ : I => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
  · have he : simplex I = (⋂ i, {x : I → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x
      simp [simplex]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  · exact fun _ hx i _ => bounds hx i

noncomputable def vertex (i : I) : simplex I :=
  ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h],by simp⟩

variable [Nonempty I] (s : I → Set (I → ℝ))
    (hs : ∀ i, IsClosed (s i))
    (hp : ∀ i x, x ∈ s i → x ∈ simplex I ∧ 0 < x i)
    (hc : ∀ x ∈ simplex I, ∃ i, x ∈ s i)

include hp hc in
private theorem sample (u : Finset (simplex I)) :
    ∃ q : I → I → ℝ, (∀ i, q i ∈ s i) ∧
      ∀ z ∈ u, ∃ i, ∀ j, q j i ≤ z.val i := by
  let V := u ∪ Finset.univ.image (vertex (I := I))
  have ht (i : I) : vertex i ∈ V :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let t (i : I) : V := ⟨vertex i,ht i⟩
  let : Nonempty V := ⟨t (Classical.arbitrary I)⟩
  let p (z : V) : I → ℝ := z.val.val
  have hb (z : V) : p z ∈ simplex I := z.val.property
  choose c h using fun z : V => hc (p z) (hb z)
  obtain ⟨q,hq,hd⟩ := Dominance.colored_tuple p c (fun z => bounds (hb z))
    (fun z => (hp _ _ (h z)).2)
    (fun i => ⟨t i,fun j hne => ite_eq_right hne⟩)
  refine ⟨fun i => p (q i),fun i => ?_,fun z hz => hd ⟨z,Finset.mem_union_left _ hz⟩⟩
  simpa only [hq] using h (q i)

include hs hp hc in
private theorem tuple :
    ∃ q : I → I → ℝ, (∀ i, q i ∈ s i) ∧
      ∀ z ∈ simplex I, ∃ i, ∀ j, q j i ≤ z i := by
  let H (z : simplex I) : Set (I → I → ℝ) := ⋃ i, ⋂ j, {q | q j i ≤ z.val i}
  have hh (z : simplex I) : IsClosed (H z) :=
    isClosed_iUnion_of_finite (fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_apply i).comp (continuous_apply j)) continuous_const)
  have hk : IsCompact (Set.pi univ s) := isCompact_univ_pi
    (fun i => (compact I).of_isClosed_subset (hs i) (fun x hx => (hp i x hx).1))
  have he (z : simplex I) (q : I → I → ℝ) :
      q ∈ H z ↔ ∃ i, ∀ j, q j i ≤ z.val i := by simp [H]
  have h (u : Finset (simplex I)) : (Set.pi univ s ∩ ⋂ i ∈ u, H i).Nonempty := by
    obtain ⟨q,hq,hd⟩ := sample s hp hc u
    exact ⟨q,fun i _ => hq i, mem_iInter₂.mpr fun z hz => (he _ _).mpr (hd z hz)⟩
  obtain ⟨q,hq,hq'⟩ := hk.inter_iInter_nonempty H hh h
  exact ⟨q,fun i => hq i (mem_univ _),fun z hz =>
    (he ⟨z,hz⟩ q).mp (mem_iInter.mp hq' _)⟩

include hs hp hc in
/-- Closed cover with each member disjoint from the opposite face. -/
theorem intersection : ∃ x, ∀ i, x ∈ s i := by
  obtain ⟨q,hq,hd⟩ := tuple s hs hp hc
  choose k _ hk using fun i => Finset.exists_max_image Finset.univ
    (fun j => q j i) Finset.univ_nonempty
  let m (i : I) := q (k i) i
  have hm (j i : I) : q j i ≤ m i := hk i j (Finset.mem_univ _)
  have hm' (i : I) : 0 < m i := (hp i _ (hq i)).2.trans_le (hm i i)
  let S := ∑ i, m i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hm' i) Finset.univ_nonempty
  have hle : S ≤ 1 := by
    have hx : (fun i => m i / S) ∈ simplex I :=
      ⟨fun i => (div_pos (hm' i) hS).le,by rw [← Finset.sum_div]; exact div_self hS.ne'⟩
    obtain ⟨i,hi⟩ := hd _ hx
    have hb : m i ≤ m i / S := hi (k i)
    exact (mul_le_mul_iff_right₀ (hm' i)).mp
      ((le_div_iff₀ hS).mp hb |>.trans_eq (mul_one _).symm)
  refine ⟨m,fun j => ?_⟩
  have he : q j = m := by
    have hsum := (hp j _ (hq j)).1.2
    have hu := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hm j i)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm j i)
    exact funext (fun i => hu.mp (le_antisymm hi (hle.trans_eq hsum.symm)) i (Finset.mem_univ _))
  rw [← he]
  exact hq j

end simplex
end OneSided.SpectrumBridge
