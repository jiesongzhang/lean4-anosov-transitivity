module

public import OneSided.CoarseDynamics

/-!
# Matching orbits without a map between quotients

A common group acting properly and coboundedly supplies a coarse
correspondence. A choice of nearby orbit representatives need not be
continuous or equivariant.
-/

@[expose] public section
open Function Metric Set Dynamics
namespace OneSided

variable {Γ X Y : Type*} [Group Γ] [MetricSpace X] [MetricSpace Y]
    [MulAction Γ X] [MulAction Γ Y] [IsIsometricSMul Γ X] [IsIsometricSMul Γ Y]
    (A : OrbitNet Γ X) (B : OrbitNet Γ Y)

namespace OrbitNet

theorem compare (R : ℝ) :
    ∃ C : ℝ, ∀ g k : Γ, dist (g • A.o) (k • A.o) ≤ R →
      dist (g • B.o) (k • B.o) ≤ C := by
  obtain ⟨C,hC⟩ := ((A.finite R).image (fun a : Γ => dist (a • B.o) B.o)).bddAbove
  refine ⟨C,fun g k h => ?_⟩
  rw [← dist_smul k⁻¹,← mul_smul,inv_smul_smul]
  apply hC
  apply mem_image_of_mem
  change dist ((k⁻¹*g) • A.o) A.o ≤ R
  rw [mul_smul,← dist_smul k,smul_inv_smul]
  exact h

variable [ProperSpace X] {F : X ≃ₜ X} {L : Y ≃ₜ Y} {θ : Γ ≃* Γ}

theorem normal_bound (hf : ∀ g x, F (g • x) = θ g • F x) (R : ℝ) :
    ∃ C : ℝ, ∀ g : Γ, ∀ x : X, dist x (g • A.o) ≤ R → dist (F x) (θ g • A.o) ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall A.o R).bddAbove_image
    (F.continuous.dist (continuous_const (y := A.o))).continuousOn
  refine ⟨C,fun g x h => ?_⟩
  have hx : g⁻¹ • x ∈ closedBall A.o R := by
    rw [mem_closedBall,← dist_smul g,smul_inv_smul]
    exact h
  have hh : dist (F (g⁻¹ • x)) A.o ≤ C := hC (mem_image_of_mem _ hx)
  rwa [← dist_smul (θ g),hf,map_inv,smul_inv_smul] at hh

theorem defect (hf : ∀ g x, F (g • x) = θ g • F x)
    (hl : ∀ g y, L (g • y) = θ g • L y)
    {R : ℝ} (s : X → Γ) (hs : ∀ x, dist x (s x • A.o) ≤ R) :
    ∃ K : ℝ, ∀ x, dist (L (s x • B.o)) (s (F x) • B.o) ≤ K := by
  obtain ⟨D,hD⟩ := A.normal_bound hf R
  obtain ⟨C,hC⟩ := A.compare B (D+R)
  refine ⟨dist (L B.o) B.o + C,fun x => ?_⟩
  rw [hl]
  apply (dist_triangle _ (θ (s x) • B.o) _).trans
  rw [dist_smul]
  exact add_le_add le_rfl (hC _ _ ((dist_triangle_left _ _ (F x)).trans
    (add_le_add (hD _ _ (hs x)) (hs _))))

end OrbitNet

/-- A graph tracked to within a uniform amount of the same group orbit. -/
def Aligned (A : OrbitNet Γ X) (B : OrbitNet Γ Y) (H : X → Y) : Prop :=
  ∃ R : ℝ, ∀ x, ∃ g : Γ, dist x (g • A.o) ≤ R ∧ dist (H x) (g • B.o) ≤ R

namespace Aligned
variable {A : OrbitNet Γ X} {B : OrbitNet Γ Y} {H : X → Y}
    (h : Aligned A B H)
include h

theorem forward (D : ℝ) :
    ∃ C : ℝ, ∀ x y : X, dist x y ≤ D → dist (H x) (H y) ≤ C := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨K,hK⟩ := A.compare B (R+D+R)
  refine ⟨R+K+R,fun x y hxy => ?_⟩
  obtain ⟨g,hg,hy⟩ := hr x
  obtain ⟨k,hk,hz⟩ := hr y
  have a := (dist_triangle_left (g • A.o) y x).trans (add_le_add hg hxy)
  have b := hK g k ((dist_triangle _ y _).trans (add_le_add a hk))
  exact (dist_triangle_right _ _ (k • B.o)).trans
    (add_le_add ((dist_triangle _ _ _).trans (add_le_add hy b)) hz)

theorem backward (D : ℝ) :
    ∃ C : ℝ, ∀ x y : X, dist (H x) (H y) ≤ D → dist x y ≤ C := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨K,hK⟩ := B.compare A (R+D+R)
  refine ⟨R+K+R,fun x y hxy => ?_⟩
  obtain ⟨g,hg,hy⟩ := hr x
  obtain ⟨k,hk,hz⟩ := hr y
  have a := (dist_triangle_left (g • B.o) (H y) (H x)).trans (add_le_add hy hxy)
  have b := hK g k ((dist_triangle _ (H y) _).trans (add_le_add a hz))
  exact (dist_triangle_right _ _ (k • A.o)).trans
    (add_le_add ((dist_triangle _ _ _).trans (add_le_add hg b)) hk)

theorem equivariant_error : ∃ C : ℝ, ∀ g : Γ, ∀ x, dist (H (g • x)) (g • H x) ≤ C := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨K,hK⟩ := A.compare B (R+R)
  refine ⟨R+K+R,fun g x => ?_⟩
  obtain ⟨u,hu,hy⟩ := hr (g • x)
  obtain ⟨v,hv,hz⟩ := hr x
  have a : dist (g • x) ((g*v) • A.o) ≤ R := by rw [mul_smul,dist_smul]; exact hv
  have b := hK u (g*v) ((dist_triangle_left _ _ (g • x)).trans (add_le_add hu a))
  have c : dist (g • H x) ((g*v) • B.o) ≤ R := by rw [mul_smul,dist_smul]; exact hz
  exact (dist_triangle_right _ _ _).trans
    (add_le_add ((dist_triangle _ _ _).trans (add_le_add hy b)) c)

theorem dense : ∃ D : ℝ, ∀ y, ∃ x, dist (H x) y ≤ D := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨C,hC⟩ := B.dense
  obtain ⟨K,hK⟩ := A.compare B R
  refine ⟨R+K+C,fun y => ?_⟩
  obtain ⟨g,hg⟩ := hC y
  obtain ⟨k,hk,hz⟩ := hr (g • A.o)
  have b := hK k g ((dist_comm _ _).trans_le hk)
  exact ⟨g • A.o,(dist_triangle_right _ _ _).trans
    (add_le_add ((dist_triangle _ _ _).trans (add_le_add hz b)) hg)⟩

end Aligned
end OneSided
