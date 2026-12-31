module

public import OneSided.LocalRectangle
public import OneSided.HolonomyDisks

/-!
# Stable disks related by unstable holonomy

In a local rectangle the bracket maps a small stable disk over a disk of
uniformly positive radius in each nearby stable leaf. Iterating this fact
gives the projection statement along an entire unstable leaf. All maps
are Borel. Neither construction uses a volume estimate.
-/

@[expose] public section

open Function Set Metric Filter
open scoped Topology
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

namespace LocalRectangle

/-- On its natural domain the bracket is continuous. Extend by the
identity to obtain a Borel transport on the whole space. -/
theorem slide (B : LocalRectangle A U) {x y : M} {r δ : ℝ}
    (hs : ∀ u ∈ A.disk x r, dist y u ≤ B.ε) (hd : δ ≤ B.r)
    (hc : ∀ z ∈ A.disk y δ, (A.disk x r ∩ U.disk z B.r).Nonempty) :
    DiskSlide A U (A.disk x r) (A.disk y δ) := by
  classical
  let s := A.disk x r
  let F := s.piecewise (B.meet y) id
  have he (u : M) (hu : u ∈ s) : F u = B.meet y u := s.piecewise_eq_of_mem _ _ hu
  have hc' : ContinuousOn (B.meet y) s :=
    B.continuous.comp (f := fun u => (y,u)) (continuous_const.prodMk continuous_id).continuousOn hs
  have hm : MeasurableSet s := A.measurableSet_leafBall _ _
  refine ⟨F,B.r,⟨hm,hc'.measurable_piecewise continuous_id.continuousOn hm,
    ⟨x,r,Subset.rfl⟩,⟨y,B.r + 1,?_⟩,?_⟩,?_⟩
  · intro u hu
    rw [he u hu]
    obtain ⟨ha,hb⟩ := (A.reach_iff _ _ _).mp (B.spec y u (hs u hu)).1
    exact ⟨ha, hb.trans_lt (lt_add_one _)⟩
  · intro u hu
    rw [he u hu]
    exact (U.reach_iff _ _ _).mp (B.spec y u (hs u hu)).2
  · intro z hz
    obtain ⟨u,hu,hu'⟩ := hc z hz
    refine ⟨u,hu,(he u hu).trans (B.eq_of_reach (hs u hu) ?_ ?_)⟩
    · exact (A.reach_iff _ _ _).mpr ⟨hz.1,hz.2.le.trans hd⟩
    · have hh := U.disk_symm hu'
      exact (U.reach_iff _ _ _).mpr ⟨hh.1,hh.2.le⟩

end LocalRectangle

namespace PathAtlas

variable (A : PathAtlas g) (U : PathAtlas g.symm)

/-- The source radius may be required to be arbitrarily small.
The three radii are uniform over all pairs of centers. -/
theorem nearby_slide (hs : Dynamics.HasTwoSidedShadowing g) {R : ℝ} (hR : 0 < R) :
    ∃ ε r δ : ℝ, 0 < ε ∧ 0 < r ∧ r ≤ R ∧ 0 < δ ∧ ∀ x y, dist x y < ε →
      DiskSlide A U (A.disk x r) (A.disk y δ) := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs hR
  let r := min R (B.ε/2)
  have hr : 0 < r := lt_min hR (half_pos B.pos)
  obtain ⟨d,hd,hint⟩ := A.small_intersections U hs hr B.r_pos
  refine ⟨min (B.ε/2) (d/2),r,min B.r (d/2),
    lt_min (half_pos B.pos) (half_pos hd),hr,min_le_left _ _,
    lt_min B.r_pos (half_pos hd),fun x y hxy => B.slide ?_ (min_le_left _ _) ?_⟩
  · intro u hu
    have hu' := mem_ball.mp (A.disk_subset_ball _ _ hu)
    linarith [dist_triangle_right y u x,dist_comm x y,(lt_min_iff.mp hxy).1,
      show r ≤ B.ε/2 from min_le_right _ _]
  · intro z hz
    apply hint x z
    have hz' := mem_ball.mp (A.disk_subset_ball _ _ hz)
    linarith [dist_triangle_right x z y,(lt_min_iff.mp hxy).2,(lt_min_iff.mp hz').2]

/-- Move back until the source center and a neighborhood of the
target center are in one rectangle, then move the entire slide forward. -/
theorem along_unstable (hs : Dynamics.HasTwoSidedShadowing g) {R : ℝ} (hR : 0 < R)
    {p z : M} (hz : Asymptotic g.symm z p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 z, ∃ s ⊆ A.disk p R, DiskSlide A U s (A.disk w δ) := by
  obtain ⟨ε,r,δ,hε,-,hr,hδ,h⟩ := A.nearby_slide U hs hR
  obtain ⟨n,hn⟩ := (hz.eventually_lt_const hε).exists
  have hf := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n
  have hp := pow_pos (zero_lt_one.trans_le A.H_ge) n
  refine ⟨δ/A.H^n,div_pos hδ hp,?_⟩
  have he : ∀ᶠ w in 𝓝 z, g.symm^[n] w ∈ ball (g.symm^[n] p) ε :=
    (g.symm.continuous.iterate n).continuousAt.eventually (isOpen_ball.eventually_mem hn)
  filter_upwards [he] with w hw
  have hsw := (h (g.symm^[n] p) (g.symm^[n] w) ((dist_comm _ _).trans_lt (mem_ball.mp hw))).advance n
  refine ⟨_,?_,hsw.mono_target ?_⟩
  · intro x hx
    have h' := A.forward_disk n (show g.symm^[n] x ∈ A.disk (g.symm^[n] p) r from hx)
    rw [hf,hf] at h'
    exact A.disk_mono _ hr h'
  · intro x hx
    have h' := A.backward_disk n hx
    rwa [mul_div_cancel₀ _ hp.ne'] at h'

end PathAtlas
end OneSided
