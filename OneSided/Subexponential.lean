module

public import OneSided.GeometricCore
public import OneSided.Distortion
public import Mathlib.Analysis.Subadditive
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The direct route from equation (1.1) to topological mixing

At each time n take the supremum of the condition numbers of the products
of length exactly n. The two norms refer to the same point and segment.
The geometric argument uses all times through n, including the empty
segment. The equivalence below relates these two distinct quantities.

This module is independent of the periodic and ergodic arguments.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace OneSided
variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cocycle

variable {g : M → M} (C : Cocycle g E)

/-- Fixed-time distortion supremum in (1.1). -/
noncomputable def Ks (n : ℕ) : ℝ := ⨆ x, distortion (segment g C.step n x)

/-- Uniform subexponential distortion on a single bundle. -/
def Equation11 : Prop := Tendsto (fun n : ℕ => log (C.Ks n) / (n : ℝ)) atTop (𝓝 0)

variable [CompactSpace M]

theorem le_Ks (n : ℕ) (x : M) : distortion (segment g C.step n x) ≤ C.Ks n :=
  le_ciSup (isCompact_range (C.regular n)).bddAbove x

variable [Nonempty M]

theorem Ks_attained (n : ℕ) : ∃ x, C.Ks n = distortion (segment g C.step n x) := by
  obtain ⟨x,hx⟩ := (isCompact_range (C.regular n)).sSup_mem (range_nonempty _)
  exact ⟨x,hx.symm⟩

theorem Ks_le_envelope {i n : ℕ} (hi : i ≤ n) : C.Ks i ≤ C.envelope n :=
  ciSup_le fun x => C.dist_le_envelope x hi

theorem envelope_eq_Ks (n : ℕ) : ∃ i ≤ n, C.envelope n = C.Ks i := by
  obtain ⟨i,hi,x,hx⟩ := C.attained n
  exact ⟨i,hi,le_antisymm (hx.le.trans (C.le_Ks i x)) (C.Ks_le_envelope hi)⟩

variable [Nontrivial E]

theorem Ks_lower (n : ℕ) : 1 ≤ C.Ks n := by
  obtain ⟨x,hx⟩ := C.Ks_attained n
  rw [hx]
  exact distortion_ge_one _

theorem log_Ks_subadditive : Subadditive (fun n => log (C.Ks n)) := by
  intro m n
  obtain ⟨x,hx⟩ := C.Ks_attained (m+n)
  change log (C.Ks (m+n)) ≤ log (C.Ks m) + log (C.Ks n)
  rw [hx]
  apply (C.subadd m n x).trans
  have ht (k : ℕ) (y : M) : C.logDist k y ≤ log (C.Ks k) :=
    log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) (C.le_Ks k y)
  exact add_le_add (ht _ _) (ht _ _)

private theorem Ks_limit :
    Tendsto (fun n : ℕ => log (C.Ks n) / (n : ℝ)) atTop (𝓝 C.log_Ks_subadditive.lim) :=
  C.log_Ks_subadditive.tendsto_lim
    ⟨0, by rintro _ ⟨n,rfl⟩; exact div_nonneg (log_nonneg (C.Ks_lower n)) (Nat.cast_nonneg _)⟩

/-- One good length per accuracy already suffices, by Fekete's lemma.
The same length must work at every base point. -/
theorem equation11_iff_good_lengths : C.Equation11 ↔
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ log (C.Ks n) < ε * n := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const hε)).exists
    exact ⟨n,hn,(div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hu⟩
  intro h
  have h0 : 0 ≤ C.log_Ks_subadditive.lim := ge_of_tendsto C.Ks_limit
    (.of_forall fun n => div_nonneg (log_nonneg (C.Ks_lower n)) (Nat.cast_nonneg _))
  have hu : C.log_Ks_subadditive.lim ≤ 0 := by
    by_contra! hp
    obtain ⟨n,hn,hlt⟩ := h _ hp
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr hlt).not_ge
      (C.log_Ks_subadditive.lim_le_div
        ⟨0, by rintro _ ⟨i,rfl⟩; exact div_nonneg (log_nonneg (C.Ks_lower i)) (Nat.cast_nonneg _)⟩
        hn.ne')
  unfold Equation11
  simpa only [le_antisymm hu h0] using C.Ks_limit

/-- Restricting the test to any given positive iterate is equivalent to
(1.1) on the original map. The limit along all times exists by subadditivity. -/
theorem equation11_iff_multiples {N : ℕ} (hN : 0 < N) :
    C.Equation11 ↔ Tendsto (fun j : ℕ => log (C.Ks (N*j)) / ((N*j : ℕ) : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => N * j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hN) tendsto_id
  refine ⟨fun h => h.comp ht, fun h => ?_⟩
  have heq := tendsto_nhds_unique (C.Ks_limit.comp ht) h
  unfold Equation11
  simpa only [heq] using C.Ks_limit

omit [Nontrivial E] in
/-- Direct transfer to the running maximum, independent of subadditivity. -/
theorem subexp_of_eq11 (h : C.Equation11) : Subexp C.envelope :=
  (Subexp.of_tendsto_zero h).envelope C.envelope_eq_Ks

/-- The running maximum costs no exponential growth. -/
theorem equation11_iff : C.Equation11 ↔ Subexp C.envelope := by
  refine ⟨C.subexp_of_eq11, ?_⟩
  intro h
  apply C.equation11_iff_good_lengths.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := h (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (A / (ε/2)) 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  refine ⟨n,Nat.cast_pos.mp h₂,?_⟩
  have hlog := log_le_log (zero_lt_one.trans_le (C.Ks_lower n))
    (C.Ks_le_envelope (i := n) le_rfl)
  linarith only [hlog, hA n, (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h₁]

/-- A uniform polynomial bound allows unbounded distortion. -/
theorem equation11_of_polynomial (d : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, ∀ x, distortion (segment g C.step n x) ≤ A * (1 + (n : ℝ)) ^ d) :
    C.Equation11 := by
  apply C.equation11_iff.mpr
  have hs : Subexp (fun _ => 1) := by
    intro δ hδ
    exact ⟨0, fun j => by rw [log_one, zero_add]; positivity⟩
  apply Subexp.envelope _ C.envelope_eq_Ks
  intro δ hδ
  obtain ⟨B,hB⟩ := log_slide_bound (fun _ => le_rfl) hs d hA hδ
  refine ⟨B, fun n => ?_⟩
  apply le_trans _ (hB n)
  apply log_le_log (zero_lt_one.trans_le (C.Ks_lower n))
  simp only [one_pow,mul_one]
  obtain ⟨x,hx⟩ := C.Ks_attained n
  rw [hx]
  apply (h n x).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (Nat.cast_nonneg n)) (Nat.le_succ d)) hA).trans
      (le_add_of_nonneg_left zero_le_one)

/-- Uniform quasiconformality implies equation (1.1). -/
theorem equation11_of_bounded {A : ℝ}
    (h : ∀ n : ℕ, ∀ x, distortion (segment g C.step n x) ≤ A) : C.Equation11 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hA := zero_le_one.trans ((distortion_ge_one _).trans (h 0 x))
  exact C.equation11_of_polynomial 0 hA (fun n y => by simpa using h n y)

end Cocycle

variable [CompactSpace M] [ConnectedSpace M]
  {f : M ≃ₜ M} (C : Cocycle (⇑f) E)

/-- Geometric inputs for a fixed positive iterate. The hypotheses describe
local plaques, volume comparison data, and the geometry of short holonomies.
They have to be instantiated separately for the smooth problem. -/
structure GeometricInputs where
  dimension : 2 ≤ Module.finrank ℝ E
  N : ℕ
  positive : 0 < N
  spectral : Spectral (power f N)
  leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N * j))

/-- Direct form of the geometric conclusion under (1.1), without the
spectral decomposition. -/
theorem no_repeller_of_eq11 {N : ℕ}
    (geometry : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) : IsEmpty (Repeller (power f N)) :=
  no_repeller geometry ((C.subexp_of_eq11 h).iterate N)

/-- Topological mixing of the original map under equation (1.1). -/
theorem mixing_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) : Mixing f :=
  mixing_of_iterate geometry.positive
    (geometry.spectral.mixing (no_repeller_of_eq11 C geometry.leaves h))

theorem transitive_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) : Transitive f :=
  (mixing_of_eq11 C geometry h).transitive

/-- Every sufficiently large iterate hits the target open set. -/
theorem open_sets_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) (U V : Set M)
    (hu : IsOpen U) (u : U.Nonempty) (hv : IsOpen V) (v : V.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ U, f^[n] x ∈ V :=
  eventually_atTop.mp (mixing_of_eq11 C geometry h U V hu u hv v)

/-- The unstable version uses the direct result for the inverse map. -/
theorem mixing_of_inverse_eq11 (D : Cocycle (⇑f.symm) E) (geometry : GeometricInputs D)
    (h : D.Equation11) : Mixing f := by
  intro U V hu u hv v
  filter_upwards [mixing_of_eq11 D geometry h V U hv v hu u] with n hn
  obtain ⟨x,hx,hy⟩ := hn
  refine ⟨_,hy,?_⟩
  rwa [(show Function.LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n]

end OneSided
