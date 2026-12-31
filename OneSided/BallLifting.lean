module

public import OneSided.CenteredFamily
public import OneSided.MetricSpeed

/-!
# Lifting ambient balls without an a priori inverse estimate

The image of the open parameter ball is open. Its possible boundary
points are images of the parameter sphere, by compactness. The lower
distance estimate excludes those points along a sufficiently short
Riemannian path. Hence every sufficiently close point admits a lift.
-/

@[expose] public section
open Manifold Metric Set Filter Function Bundle
open scoped ENNReal Topology
namespace OneSided

variable {W H M X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsRiemannianManifold I M]

theorem riemannian_ball_preconnected (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsRiemannianManifold I M] (x : M) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball x r) := by
  apply isPreconnected_of_forall_pair
  intro y hy z hz
  have connect (u : M) (hu : u ∈ ball x r) :
      ∃ S ⊆ ball x r, IsPreconnected S ∧ x ∈ S ∧ u ∈ S := by
    have he : riemannianEDist I x u < ENNReal.ofReal r := by
      rwa [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff hr,dist_comm]
    obtain ⟨γ,hx,hu',hγ,hg⟩ := exists_lt_of_riemannianEDist_lt he
    refine ⟨γ '' Icc 0 1,?_,isPreconnected_Icc.image γ hγ.continuousOn,
      ⟨0,left_mem_Icc.mpr zero_le_one,hx⟩,⟨1,right_mem_Icc.mpr zero_le_one,hu'⟩⟩
    rintro _ ⟨t,ht,rfl⟩
    have hs := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2))
      hx (rfl : γ t = γ t) ht.1
    have he' := (hs.trans (pathELength_mono le_rfl ht.2)).trans_lt hg
    rwa [← IsRiemannianManifold.out,edist_dist,ENNReal.ofReal_lt_ofReal_iff hr,dist_comm] at he'
  obtain ⟨A,hA,ha,hax,hay⟩ := connect y hy
  obtain ⟨B,hB,hb,hbx,hbz⟩ := connect z hz
  exact ⟨A ∪ B,union_subset hA hB,Or.inl hay,Or.inr hbz,ha.union x hax hbx hb⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem lift_of_lower {φ : X → M} {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (hφ : ∀ z, ‖z‖ ≤ d → IsLocalDiffeomorphAt 𝓘(ℝ,X) I 1 φ z)
    (hl : ∀ z, ‖z‖ ≤ d → ‖z‖ ≤ L * dist (φ z) (φ 0)) :
    ball (φ 0) (d/L) ⊆ φ '' ball 0 d := by
  have ho : IsOpen (φ '' ball 0 d) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    have D := hφ z (mem_closedBall_zero_iff.mp (ball_subset_closedBall hz))
    have hx : D.localInverse (φ z) ∈ ball 0 d := by
      rwa [D.localInverse_left_inv D.localInverse_mem_target]
    filter_upwards [D.continuousAt_localInverse.eventually (isOpen_ball.mem_nhds hx),
      D.localInverse_eventuallyEq_right] with y hy he
    exact ⟨_,hy,he⟩
  have hc : IsCompact (φ '' closedBall 0 d) :=
    (isCompact_closedBall _ _).image_of_continuousOn (fun z hz =>
      (hφ z (mem_closedBall_zero_iff.mp hz)).contMDiffAt.continuousAt.continuousWithinAt)
  have hb := div_pos hd hL
  apply (riemannian_ball_preconnected I (φ 0) hb).subset_of_closure_inter_subset ho
    ⟨φ 0,mem_ball_self hb,mem_image_of_mem φ (mem_ball_self hd)⟩
  rintro y ⟨hy,hz⟩
  obtain ⟨z,hz',rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hc.isClosed hy
  rw [mem_ball,lt_div_iff₀ hL,mul_comm] at hz
  exact ⟨z,mem_ball.mpr ((dist_zero_right z).trans_lt
    ((hl z (mem_closedBall_zero_iff.mp hz')).trans_lt hz)),rfl⟩

end OneSided
