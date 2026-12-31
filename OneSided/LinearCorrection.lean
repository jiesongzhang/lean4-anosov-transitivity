module

public import OneSided.CentralCoordinates
public import OneSided.OrbitSplice

/-!
# Uniform bounded corrections for a linear difference equation

Translate global shadowing on the vector space into an inhomogeneous
recurrence. The bound is a compact set chosen before the input sequence.
This order of quantifiers is needed for central induction.
-/

@[expose] public section
noncomputable section
open Function Set Metric
namespace OneSided
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem two_sided_recursion (A : W ≃L[ℝ] W) (e : ℤ → W) :
    ∃ w : ℤ → W, ∀ i : ℤ, w (i+1) = A (w i) - e i := by
  let p : ℕ → W := Nat.rec 0 (fun i v => A v - e i)
  let q : ℕ → W := Nat.rec 0 (fun i v => A.symm (v + e (-↑i-1)))
  let w : ℤ → W := fun i => if 0 ≤ i then p i.toNat else q (-i).toNat
  have hp (i : ℕ) : w i = p i := by simp [w]
  have hq (i : ℕ) : w (-↑i) = q i := by
    cases i with
    | zero => rfl
    | succ i => unfold w; rw [ite_eq_right (by omega),neg_neg,Int.toNat_natCast]
  refine ⟨w,fun i => ?_⟩
  cases i with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast,← Nat.cast_succ,hp,hp]
  | negSucc i =>
    change w (-((i+1 : ℕ) : ℤ)+1) = A (w (-((i+1 : ℕ) : ℤ))) - e (-((i+1 : ℕ) : ℤ))
    rw [show -((i+1 : ℕ) : ℤ)+1 = -↑i by omega,hq,hq,
      show -((i+1 : ℕ) : ℤ) = -↑i-1 by omega]
    change q i = A (A.symm (q i + e (-↑i-1))) - e (-↑i-1)
    rw [A.apply_symm_apply,add_sub_cancel_right]

theorem linear_correction [FiniteDimensional ℝ W] (A : W ≃L[ℝ] W)
    (h : GlobalShadow A.toHomeomorph) {K : Set W} (hK : IsCompact K) :
    ∃ B : Set W, IsCompact B ∧ ∀ e : ℤ → W, (∀ i, e i ∈ K) →
      ∃ v : ℤ → W, (∀ i, v i ∈ B) ∧ ∀ i : ℤ, v (i+1) = e i + A (v i) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  obtain ⟨C,hC⟩ := h R
  refine ⟨closedBall 0 C,isCompact_closedBall _ _,fun e he => ?_⟩
  obtain ⟨w,hw⟩ := two_sided_recursion A e
  have hj (i : ℤ) : dist (A.toHomeomorph (w i)) (w (i+1)) ≤ R := by
    change dist (A (w i)) (w (i+1)) ≤ R
    rw [hw,dist_eq_norm,sub_sub_cancel]
    simpa only [mem_closedBall,dist_zero_right] using hR (he i)
  obtain ⟨z,hz⟩ := hC w hj
  refine ⟨fun i => (A.toHomeomorph^i) z - w i,fun i => ?_,fun i => ?_⟩
  · simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hz i
  · dsimp only
    rw [← Splice.step,hw,map_sub]
    change A ((A.toHomeomorph^i) z) - _ = _
    abel

end OneSided
