module

public import OneSided.CoarseContinuity
public import Mathlib.Data.Int.Interval

/-!
# Splicing a prescribed central interval into two selected tails

The matching map has coarsely dense image. Use one nearby point of
that image just beyond each endpoint, independently of the other.
Bounded product on the source splices the two tails. The error there
can depend on the interval, whereas shadowing on the target controls
the central interval uniformly. These two bounds serve different roles.
-/

@[expose] public section
open Function Filter Set Dynamics Metric Topology
namespace OneSided
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X ≃ₜ X} {L : Y ≃ₜ Y} {H : X → Y}

namespace Splice

def path (L : Y ≃ₜ Y) (n : ℕ) (a b y : Y) (k : ℤ) : Y :=
  if k < -(n : ℤ) then (L^k) a else if (n : ℤ) < k then (L^k) b else (L^k) y

theorem step (L : Y ≃ₜ Y) (k : ℤ) (y : Y) : L ((L^k) y) = (L^(k+1)) y := by
  rw [add_comm,homeomorph_zpow_add_apply,zpow_one]

theorem jump {n : ℕ} {a b y : Y} {R : ℝ} (hr : 0 ≤ R)
    (ha : dist ((L^(-(n : ℤ))) a) ((L^(-(n : ℤ))) y) ≤ R)
    (hb : dist ((L^((n : ℤ)+1)) b) ((L^((n : ℤ)+1)) y) ≤ R) (k : ℤ) :
    dist (L (path L n a b y k)) (path L n a b y (k+1)) ≤ R := by
  by_cases h : k < -(n : ℤ)
  · rw [path,ite_eq_left h,step,path]
    rcases lt_or_eq_of_le (show k+1 ≤ -(n : ℤ) by omega) with hm|hm
    · rwa [ite_eq_left hm,dist_self]
    · rw [hm,ite_eq_right (lt_irrefl _),ite_eq_right (by omega)]
      exact ha
  rw [path,ite_eq_right h,path,ite_eq_right (show ¬ k + 1 < -(n : ℤ) by omega)]
  by_cases h' : (n : ℤ) < k
  · rwa [ite_eq_left h',ite_eq_left (by omega),step,dist_self]
  rw [ite_eq_right h',step]
  by_cases he : k = (n : ℤ)
  · rw [he,ite_eq_left (by omega),dist_comm]
    exact hb
  rwa [ite_eq_right (by omega),dist_self]

/-- Agreement with each tail up to a bounded error implies a bound
on the whole spliced path. The middle interval is finite. -/
theorem whole {a b z : Y} (n : ℕ) (y : Y)
    (ha : ∃ C : ℝ, ∀ k : ℕ, dist (L.symm^[k] z) (L.symm^[k] a) ≤ C)
    (hb : ∃ C : ℝ, ∀ k : ℕ, dist (L^[k] z) (L^[k] b) ≤ C) :
    ∃ K : ℝ, ∀ k : ℤ, dist ((L^k) z) (path L n a b y k) ≤ K := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨D,hD⟩ := ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).image
    (fun k => dist ((L^k) z) ((L^k) y))).bddAbove
  refine ⟨max D (max A B),fun k => ?_⟩
  unfold path
  split_ifs with h h'
  · have he : k = -(((-k).toNat : ℕ) : ℤ) := by omega
    rw [he,← homeomorph_symm_zpow_apply,← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate,homeomorph_zpow_natCast_eq_iterate]
    exact le_max_of_le_right (le_max_of_le_left (hA _))
  · have he : k = (k.toNat : ℤ) := by omega
    rw [he,homeomorph_zpow_natCast_eq_iterate,homeomorph_zpow_natCast_eq_iterate]
    exact le_max_of_le_right (le_max_of_le_right (hB _))
  · exact le_max_of_le_left (hD (mem_image_of_mem _ (show k ∈ Icc (-(n : ℤ)) (n : ℤ)
      from ⟨le_of_not_gt h,le_of_not_gt h'⟩)))

end Splice

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [IsIsometricSMul Γ X]
    [IsIsometricSMul Γ Y] {A : OrbitNet Γ X} {B : OrbitNet Γ Y}

theorem Aligned.bracket (h : Aligned A B H) (hs : Semiconj H F L) (prod : BoundedProduct F)
    (n : ℕ) (y : Y) (a b : X) :
    ∃ v : X, ∃ D : ℝ, ∀ k : ℤ,
      dist ((L^k) (H v)) (Splice.path L n (H a) (H b) y k) ≤ D := by
  obtain ⟨v,⟨⟨C,hC⟩,⟨D,hD⟩⟩,-⟩ := prod b a
  obtain ⟨p,hp⟩ := h.forward C
  obtain ⟨q,hq⟩ := h.forward D
  refine ⟨v,Splice.whole n y ⟨q,fun k => ?_⟩ ⟨p,fun k => ?_⟩⟩
  · have z := hq _ _ (hD k)
    simpa only [← homeomorph_zpow_natCast_eq_iterate,homeomorph_symm_zpow_apply,
      matched_iterates hs] using z
  · simpa only [hs.iterate_right k _] using hp _ _ (hC k)

theorem Aligned.windows (h : Aligned A B H) (hs : Semiconj H F L)
    (prod : BoundedProduct F) (ex : BoundedExpansive L) (sh : GlobalShadow L) :
    ∃ C : ℝ, ∀ y : Y, ∀ n : ℕ, ∃ z ∈ range H, ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ n →
      dist ((L^k) z) ((L^k) y) ≤ C := by
  obtain ⟨R,hR⟩ := h.dense
  obtain ⟨C,hC⟩ := sh (max 0 R)
  have near (i : ℤ) (y : Y) : ∃ x, dist ((L^i) (H x)) ((L^i) y) ≤ max 0 R := by
    obtain ⟨u,hu⟩ := hR ((L^i) y)
    obtain ⟨x,rfl⟩ := (F^i).surjective u
    exact ⟨x,by rw [← matched_iterates hs]; exact le_max_of_le_right hu⟩
  refine ⟨C,fun y n => ?_⟩
  obtain ⟨a,ha⟩ := near (-(n : ℤ)) y
  obtain ⟨b,hb⟩ := near ((n : ℤ)+1) y
  obtain ⟨z,hz⟩ := hC _ (Splice.jump (le_max_left _ _) ha hb)
  obtain ⟨v,D,hD⟩ := h.bracket hs prod n y a b
  have he : H v = z := ex _ _ ⟨D+C,fun k =>
    (dist_triangle_right _ _ _).trans (add_le_add (hD k) (hz k))⟩
  refine ⟨z,⟨v,he⟩,fun k hk hk' => ?_⟩
  simpa only [Splice.path,ite_eq_right (not_lt.mpr hk),ite_eq_right (not_lt.mpr hk')] using hz k

end OneSided
