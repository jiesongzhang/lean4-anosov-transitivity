module

public import OneSided.IntrinsicBack
public import OneSided.LeafLength

/-!
# Passing from short ambient secants to intrinsic speeds

Inside a small neighborhood a minimizing ambient-speed path between two
points of the same leaf stays in the larger neighborhood. A bound for the
ambient chords of the image then bounds intrinsic distances. Apply this
also to the inverse to transport both speed inequalities.
-/

@[expose] public section

open Filter Metric Set Topology unitInterval
namespace OneSided.OrbitLeaf

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {x y : M} {z : OrbitLeaf A x}

/-- The chord bound is needed only in a neighborhood of the given pair. -/
theorem intrinsic_upper {F : OrbitLeaf A x → OrbitLeaf A y} (hF : Continuous F)
    {h : ℝ} (hh : 0 ≤ h)
    (hb : ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      dist (F p.1).pt (F p.2).pt ≤ h * dist p.1.pt p.2.pt) :
    ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z), dist (F p.1) (F p.2) ≤ h * dist p.1 p.2 := by
  obtain ⟨U,ho,hz,hu⟩ := exists_nhds_square hb
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho z hz
  have hnear := ball_mem_nhds z (show 0 < r / 3 by positivity)
  filter_upwards [prod_mem_nhds hnear hnear] with p hp
  obtain ⟨c,hc,ha,hb',hL⟩ := (p.1.least_ambient_speed p.2).1
  have him (s : I) : c s ∈ U := by
    apply hrU
    have hst := subarc_bound c hc hL s 0
    rw [ha, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
      abs_of_nonneg s.property.1] at hst
    have hsp := hst.trans (mul_le_of_le_one_right dist_nonneg s.property.2)
    apply mem_ball.mpr
    linarith only [hsp, dist_triangle_right p.1 p.2 z, dist_triangle (c s) p.1 z,
      mem_ball.mp hp.1, mem_ball.mp hp.2]
  have hpath : dist (F (c 0)) (F (c 1)) ≤ h * dist p.1 p.2 := by
    apply dist_le_of_ambient_path (F ∘ c) (hF.comp hc)
    intro s t
    have chord : dist (F (c s)).pt (F (c t)).pt ≤ h * dist (c s).pt (c t).pt :=
      hu (mk_mem_prod (him s) (him t))
    rw [mul_assoc]
    exact chord.trans (mul_le_mul_of_nonneg_left (hL s t) hh)
  rwa [ha,hb'] at hpath

/-- The lower chord bound is used on the inverse image of a short
minimizing path. No convexity of the leaf neighborhood is assumed. -/
theorem intrinsic_speeds (F : OrbitLeaf A x ≃ₜ OrbitLeaf A y) {l h : ℝ}
    (hl : 0 < l) (hh : 0 ≤ h)
    (hb : ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      l * dist p.1.pt p.2.pt ≤ dist (F p.1).pt (F p.2).pt ∧
      dist (F p.1).pt (F p.2).pt ≤ h * dist p.1.pt p.2.pt) :
    ∃ U : Set (OrbitLeaf A x), IsOpen U ∧ z ∈ U ∧ ∀ u ∈ U, ∀ v ∈ U,
      l * dist u v ≤ dist (F u) (F v) ∧ dist (F u) (F v) ≤ h * dist u v := by
  have hi : ∀ᶠ q : OrbitLeaf A y × OrbitLeaf A y in 𝓝 (F z,F z),
      dist (F.symm q.1).pt (F.symm q.2).pt ≤ l⁻¹ * dist q.1.pt q.2.pt := by
    have ht : Tendsto (Prod.map F.symm F.symm) (𝓝 (F z,F z)) (𝓝 (z,z)) := by
      simpa only [Prod.map_apply, Homeomorph.symm_apply_apply] using
        (F.symm.continuous.prodMap F.symm.continuous).tendsto (F z,F z)
    filter_upwards [ht.eventually hb] with q hq
    rw [le_inv_mul_iff₀ hl]
    rcases q with ⟨q,r⟩
    simpa only [Prod.map_apply, Homeomorph.apply_symm_apply] using hq.1
  have upper := intrinsic_upper F.continuous hh (hb.mono fun _ h => h.2)
  have lower := intrinsic_upper F.symm.continuous (inv_pos.mpr hl).le hi
  have ht := (F.continuous.prodMap F.continuous).tendsto (z,z)
  obtain ⟨U,ho,hz,hu⟩ := exists_nhds_square (upper.and (ht.eventually lower))
  refine ⟨U,ho,hz,fun p hp q hq => ?_⟩
  have b := hu (mk_mem_prod hp hq)
  refine ⟨?_,b.1⟩
  rw [← le_inv_mul_iff₀ hl]
  simpa only [Prod.map_apply, Homeomorph.symm_apply_apply] using b.2

end OneSided.OrbitLeaf
