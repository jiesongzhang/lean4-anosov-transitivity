module

public import OneSided.Bracket
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Exponential closing from cyclic shadowing and contracting orbit cores

The shadowing scale is chosen before the length and the initial point.
An orbit bracket splits the discrepancy into a forward and a backward
contracting part. Their endpoint sizes control one another, so neither
a Lipschitz estimate on the bracket nor an estimate on the modulus of
cyclic shadowing is needed. The result concerns orbit positions only.
-/

@[expose] public section

open Function Set
namespace OneSided

variable {M : Type} [MetricSpace M]

/-- Uniform shadowing of every cycle of sufficiently small jumps. -/
def CyclicShadowing (g : M → M) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, 0 < n → ∀ q : Fin n → M,
      (∀ i, dist (g (q i)) (q (finRotate n i)) < δ) →
        ∃ j : Fin n → M, Semiconj j (finRotate n) g ∧
          ∀ i, dist (j i) (q i) < η

/-- A cycle with a single jump gives an orbit which shadows the original
segment through its last endpoint and returns in exactly the stated number
of steps. The least period may divide that number. -/
theorem CyclicShadowing.closing {g : M → M} (h : CyclicShadowing g)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) < η := by
  obtain ⟨δ,hδ,hshadow⟩ := h (η / 2) (half_pos hη)
  refine ⟨min δ (η / 2), lt_min hδ (half_pos hη), ?_⟩
  rintro (_ | n) hn x hx
  · exact absurd hn (lt_irrefl _)
  let q : Fin (n+1) → M := fun i => g^[i.val] x
  have hq : ∀ i, dist (g (q i)) (q (finRotate (n+1) i)) < δ := by
    rintro ⟨i,hi⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [finRotate_of_lt hlt]
      change dist (g (g^[i] x)) (g^[i+1] x) < δ
      rwa [iterate_succ_apply', dist_self]
    · rw [finRotate_last']
      change dist (g (g^[i] x)) x < δ
      rw [← iterate_succ_apply' g i x]
      exact (lt_min_iff.mp hx).1
  obtain ⟨j,hj,hnear⟩ := hshadow (n+1) hn q hq
  have horbit (i : ℕ) (hi : i < n+1) : g^[i] (j 0) = j ⟨i,hi⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), ← hj, finRotate_of_lt (by omega : i < n)]
  have hper : g^[n+1] (j 0) = j 0 := by
    rw [iterate_succ_apply', horbit n (by omega), ← hj, finRotate_last']
    rfl
  refine ⟨j 0, hper, ?_⟩
  intro i hi
  rcases hi.lt_or_eq with hlt | rfl
  · rw [horbit i hlt, dist_comm]
    exact (hnear ⟨i,hlt⟩).trans (half_lt_self hη)
  · rw [hper]
    have h0 : dist (j 0) x < η / 2 := hnear 0
    linarith [(lt_min_iff.mp hx).2, dist_triangle (g^[n+1] x) x (j 0), dist_comm x (j 0)]

/-- The part of an adapted local product used to improve shadowing.
Each core contracts toward its center. -/
structure ContractingCores (g : M ≃ₜ M) (γ ε τ : ℝ) : Prop where
  γ_pos : 0 < γ
  ε_pos : 0 < ε
  τ_nonneg : 0 ≤ τ
  τ_lt : τ < 1
  bracket : ∀ x y, dist x y < ε →
    (orbitCore g γ x ∩ orbitCore g.symm γ y).Nonempty
  stable : ∀ x z, z ∈ orbitCore g γ x → ∀ i : ℕ,
    dist (g^[i] z) (g^[i] x) ≤ τ ^ i * dist z x
  unstable : ∀ y z, z ∈ orbitCore g.symm γ y → ∀ i : ℕ,
    dist (g.symm^[i] z) (g.symm^[i] y) ≤ τ ^ i * dist z y

variable {g : M ≃ₜ M} {γ ε τ : ℝ}

/-- Reuse the intersections and unstable rate of the intrinsic bracket data. -/
theorem OrbitBrackets.contractingCores {S : M → Type} [∀ x, MetricSpace (S x)]
    {o : ∀ x, S x} {incl : ∀ x, S x → M} (B : OrbitBrackets g S o incl)
    (hγ : 0 < B.γ) (hs : ∀ x z, z ∈ orbitCore g B.γ x → ∀ i : ℕ,
      dist (g^[i] z) (g^[i] x) ≤ B.τ ^ i * dist z x) :
    ContractingCores g B.γ B.ε B.τ :=
  ⟨hγ, B.ε_pos, B.τ_nonneg, B.τ_lt, B.bracket, hs, B.unstable⟩

namespace ContractingCores

private theorem cancel {i n : ℕ} (hi : i ≤ n) (x : M) :
    g.symm^[n-i] (g^[n] x) = g^[i] x := by
  have h : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  have eq : g^[n] x = g^[n-i] (g^[i] x) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hi]
  rw [eq, h.iterate (n-i)]

variable (H : ContractingCores g γ ε τ)
include H

/-- If two segments stay close, the original unstable leg of the bracket
remains in the backward orbit core all the way to the last time. -/
private theorem extend {n : ℕ} {x y z : M}
    (hs : z ∈ orbitCore g γ x) (hu : z ∈ orbitCore g.symm γ y)
    (hnear : ∀ i ≤ n, dist (g^[i] x) (g^[i] y) ≤ (1 - τ) * γ) :
    g^[n] z ∈ orbitCore g.symm γ (g^[n] y) := by
  intro j
  rcases le_or_gt n j with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hinv : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
    rw [Nat.add_comm, iterate_add_apply, iterate_add_apply, hinv.iterate n z, hinv.iterate n y]
    exact hu k
  · have eq (a : M) : g.symm^[j] (g^[n] a) = g^[n-j] a := by
      simpa only [Nat.sub_sub_self h.le] using cancel (g := g) (Nat.sub_le n j) a
    rw [eq, eq]
    have hz : dist z x ≤ γ := hs 0
    have hrate : τ ^ (n-j) ≤ τ := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one H.τ_nonneg H.τ_lt.le (by omega : 1 ≤ n-j)
    have hleg := (H.stable x z hs (n-j)).trans
      (mul_le_mul hrate hz dist_nonneg H.τ_nonneg)
    refine (dist_triangle _ (g^[n-j] x) _).trans ?_
    linarith [hnear (n-j) (Nat.sub_le n j)]

/-- The maximum of the endpoint sizes is at most the common budget. -/
private theorem endpoints {a b K : ℝ}
    (ha : a ≤ τ * b + (1 - τ) * K) (hb : b ≤ τ * a + (1 - τ) * K) :
    a ≤ K ∧ b ≤ K := by
  have h : max a b ≤ τ * max a b + (1 - τ) * K := by
    exact max_le (ha.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (le_max_right a b) H.τ_nonneg) _))
      (hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left a b) H.τ_nonneg) _))
  apply max_le_iff.mp
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr H.τ_lt)).mp
  linarith

/-- Uniform closeness on a finite segment improves to exponential decay
away from its two endpoints. -/
theorem segment {n : ℕ} (hn : 0 < n) {x y : M} {K : ℝ} (hγ : K ≤ γ)
    (hxy : dist x y < ε)
    (hnear : ∀ i ≤ n, dist (g^[i] x) (g^[i] y) ≤ (1 - τ) * K) :
    ∀ i ≤ n, dist (g^[i] x) (g^[i] y) ≤ (2 * K) * τ ^ min i (n-i) := by
  obtain ⟨z,hs,hu⟩ := H.bracket x y hxy
  have hend := H.extend hs hu (n := n) fun i hi =>
    (hnear i hi).trans (mul_le_mul_of_nonneg_left hγ (sub_nonneg.mpr H.τ_lt.le))
  have hleft (i : ℕ) : dist (g^[i] x) (g^[i] z) ≤ τ ^ i * dist z x :=
    (dist_comm _ _).le.trans (H.stable x z hs i)
  have hright (i : ℕ) (hi : i ≤ n) :
      dist (g^[i] z) (g^[i] y) ≤ τ ^ (n-i) * dist (g^[n] z) (g^[n] y) := by
    have h := H.unstable _ _ hend (n-i)
    rwa [cancel hi, cancel hi] at h
  have hrate : τ ^ n ≤ τ := by
    simpa only [pow_one] using pow_le_pow_of_le_one H.τ_nonneg H.τ_lt.le hn
  have h0 : dist z y ≤ τ * dist (g^[n] z) (g^[n] y) := by
    simpa only [Nat.sub_zero, iterate_zero_apply] using
      (hright 0 (Nat.zero_le n)).trans (mul_le_mul_of_nonneg_right
        (show τ ^ (n-0) ≤ τ from hrate) dist_nonneg)
  have h1 : dist (g^[n] z) (g^[n] x) ≤ τ * dist z x :=
    (H.stable x z hs n).trans (mul_le_mul_of_nonneg_right hrate dist_nonneg)
  have hnear0 : dist x y ≤ (1 - τ) * K := hnear 0 (Nat.zero_le n)
  obtain ⟨ha,hb⟩ := H.endpoints
    ((dist_triangle z y x).trans (add_le_add h0 ((dist_comm _ _).le.trans hnear0)))
    ((dist_triangle (g^[n] z) (g^[n] x) (g^[n] y)).trans (add_le_add h1 (hnear n le_rfl)))
  intro i hi
  have hleft' := (hleft i).trans (mul_le_mul
    (pow_le_pow_of_le_one H.τ_nonneg H.τ_lt.le (min_le_left i (n-i))) ha dist_nonneg
    (pow_nonneg H.τ_nonneg _))
  have hright' := (hright i hi).trans (mul_le_mul
    (pow_le_pow_of_le_one H.τ_nonneg H.τ_lt.le (min_le_right i (n-i))) hb dist_nonneg
    (pow_nonneg H.τ_nonneg _))
  refine (dist_triangle _ (g^[i] z) _).trans ((add_le_add hleft' hright').trans ?_)
  linarith

/-- The rate is fixed by the orbit cores. Any positive coefficient can
be prescribed by making the return threshold small enough, independently
of the point and the return time. -/
theorem exponential_closing (hc : CyclicShadowing g) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧
        ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ η * τ ^ min i (n-i) := by
  intro η hη
  let K := min γ (η / 2)
  have hK : 0 < K := lt_min H.γ_pos (half_pos hη)
  obtain ⟨δ,hδ,hclose⟩ := hc.closing _ (lt_min H.ε_pos (mul_pos (sub_pos.mpr H.τ_lt) hK))
  refine ⟨δ, hδ, ?_⟩
  intro n hn x hx
  obtain ⟨p,hp,hnear⟩ := hclose n hn x hx
  have hxy : dist x p < ε := (lt_min_iff.mp (hnear 0 (Nat.zero_le n))).1
  have h := H.segment hn (min_le_left γ (η / 2)) hxy
    (fun i hi => (lt_min_iff.mp (hnear i hi)).2.le)
  refine ⟨p,hp,fun i hi => (h i hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [show K ≤ η / 2 from min_le_right _ _])
    (pow_nonneg H.τ_nonneg _)

end ContractingCores
end OneSided
