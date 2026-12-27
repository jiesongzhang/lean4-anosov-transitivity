module

public import OneSided.Equation11

/-!
# A pointwise zero distortion rate suffices

For each accuracy each point may choose its own good block length.
An open cover gives a uniform bound on these lengths. Concatenating
good blocks leaves only one bounded remainder. No invariant measure,
recurrence, or periodic approximation enters this proof.
-/

@[expose] public section

open Set Filter Real
open scoped Topology
namespace OneSided.Cocycle

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nontrivial E] [CompactSpace M] [Nonempty M] {g : M → M} (C : Cocycle g E)

/-- The length is allowed to depend on the point, even at a fixed accuracy. -/
theorem equation11_of_local_lengths
    (h : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ C.logDist n x < ε * n) :
    C.Equation11 := by
  apply C.equation11_iff.mpr
  intro ε hε
  let U (N : ℕ) := ⋃ n ∈ Icc 1 N, {x | C.logDist n x < ε * n}
  have ho (N : ℕ) : IsOpen (U N) := by
    apply isOpen_biUnion
    intro n _
    exact isOpen_lt ((C.regular n).log (fun x =>
      (zero_lt_one.trans_le (distortion_ge_one _)).ne')) continuous_const
  have mono : Monotone U := by
    intro i j hij x hx
    obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,⟨hn.1,hn.2.trans hij⟩,hn'⟩
  have cover : univ ⊆ ⋃ N, U N := by
    intro x _
    obtain ⟨n,hn,hn'⟩ := h x ε hε
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨n,⟨hn,le_rfl⟩,hn'⟩⟩
  obtain ⟨N,hN⟩ := isCompact_univ.elim_directed_cover U ho cover mono.directed_le
  have bound (m : ℕ) (x : M) : C.logDist m x ≤ log (C.envelope N) + ε * m := by
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      by_cases hm : m ≤ N
      · exact (log_le_log (zero_lt_one.trans_le (distortion_ge_one _))
          (C.dist_le_envelope x hm)).trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨n,hn,hn'⟩ := mem_iUnion₂.mp (hN (mem_univ x))
      have hblock : C.logDist n x < ε * n := hn'
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (hn.2.trans (le_of_not_ge hm))
      have hshort : i < m := by have := hn.1; omega
      have htail := ih i hshort (g^[n] x)
      rw [hi, Nat.cast_add]
      apply (C.subadd n i x).trans
      linarith only [hblock, htail]
  refine ⟨log (C.envelope N), fun j => ?_⟩
  obtain ⟨i,hi,x,hx⟩ := C.attained j
  rw [hx]
  exact (bound i x).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi) hε.le) _)

/-- Uniformity of the pointwise zero exponent follows from compactness. -/
theorem equation11_of_pointwise_zero
    (h : ∀ x, Tendsto (fun n : ℕ => C.logDist n x / (n : ℝ)) atTop (𝓝 0)) :
    C.Equation11 := by
  apply C.equation11_of_local_lengths
  intro x ε hε
  obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop 0).and ((h x).eventually_lt_const hε)).exists
  exact ⟨n,hn,(div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hu⟩

/-- Exact conformality at one step is a special case. -/
theorem equation11_of_zero_step (h : ∀ x, log (distortion (C.step x)) = 0) :
    C.Equation11 := by
  apply C.equation11_of_local_lengths
  intro x ε hε
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  have he : C.logDist 1 x = log (distortion (C.step x)) := rfl
  rwa [he,h x,Nat.cast_one,mul_one]

end OneSided.Cocycle
