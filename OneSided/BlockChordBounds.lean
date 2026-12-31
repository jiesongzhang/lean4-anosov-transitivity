module

public import OneSided.BlockDifferential
public import OneSided.HolonomyChords

/-!
# Uniform bounds for the horizontal coordinates of a stable chord

An orbit core for a positive power lies inside the original boxes at
all intermediate times once the radius is small. Every representative
of the chord then belongs to the actual stable graph, so its norm is
controlled by the horizontal component alone.
-/

@[expose] public section
open Function Filter Metric Set Topology
namespace OneSided.BlockCharts.StableModel

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {N : ℕ} {B : BlockCharts f E V}
  (P : B.StableModel)

private theorem small_core (f : M ≃ₜ M) (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x z, z ∈ orbitCore (power f N) δ x →
      ∀ i : ℕ, dist (f^[i] x) (f^[i] z) < r := by
  let L (x : M) (i : Fin N) := f^[i.val] x
  have hc : Continuous L := continuous_pi fun i => f.continuous.iterate i.val
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) r hr
  refine ⟨δ/2,half_pos hδ,fun x z hz i => ?_⟩
  have hu := (dist_pi_lt_iff hr).mp
    (h (((dist_comm _ _).trans_le (hz (i/N))).trans_lt (half_lt_self hδ)))
    ⟨i%N,Nat.mod_lt _ hN⟩
  rw [← Nat.mod_add_div i N,iterate_add_apply,iterate_add_apply,iterate_mul]
  exact hu

/-- All four inequalities refer to the same representative. The last
one-step identity uses the representative at the next point as well. -/
structure CoordinateBounds (r : ℝ) (x z : M) : Prop where
  lift : B.φ x (P.coord x z) = z
  small : ‖P.coord x z‖ ≤ r
  upper : ‖P.coord x z‖ ≤ B.B * dist x z
  lower : dist x z ≤ B.A * ‖(P.coord x z).1‖
  step : B.ψ x (f x) (P.coord x z) = P.coord (f x) (f z)

omit [CompactSpace M] in
private theorem norm_le_horizontal (x z : M)
    (hs : ∀ i : ℕ, dist (f^[i] x) (f^[i] z) < P.ρ) (hr : ‖P.coord x z‖ ≤ P.R) :
    ‖P.coord x z‖ ≤ ‖(P.coord x z).1‖ := by
  have h := P.graph_bound x ((norm_fst_le _).trans hr) (norm_zero.trans_le P.pos.le)
  rw [P.graph_zero,dist_zero_right,dist_zero_right,graph,P.identify x z hs] at h
  exact h

/-- Uniformity for the power is paid only once, by shrinking the
radius of the ambient stable core. -/
theorem coordinate_bounds (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x z, z ∈ orbitCore (power f N) δ x →
      ∀ i : ℕ, P.CoordinateBounds r (f^[i] x) (f^[i] z) := by
  obtain ⟨d,hd,h⟩ := uniform_blocks (g := f)
    (P := fun x y a b => dist (B.φ x a) (B.φ x b) ≤ B.A * dist a b ∧
      (f (B.φ x a) = B.φ y b ↔ B.ψ x y a = b))
    (fun x => (B.germ x).mono fun _ ht => ht.2.2)
  let u := min r (min d P.R)
  have hu : 0 < u := lt_min hr (lt_min hd P.pos)
  obtain ⟨δ,hδ,hs⟩ := small_core f hN (lt_min P.radius (div_pos hu B.posB))
  refine ⟨δ,hδ,fun x z hz i => ?_⟩
  let a := f^[i] x
  let b := f^[i] z
  have hall (j : ℕ) : dist (f^[j] a) (f^[j] b) < min P.ρ (u/B.B) := by
    simpa only [a,b,iterate_add_apply] using hs x z hz (j+i)
  have near (j) := (lt_min_iff.mp (hall j)).1
  have hb (j : ℕ) : ‖P.coord (f^[j] a) (f^[j] b)‖ ≤ u := by
    exact (P.lift _ _ (near j)).2.trans ((mul_comm _ _).trans_le
      ((lt_div_iff₀ B.posB).mp (lt_min_iff.mp (hall j)).2).le)
  have he (j : ℕ) : P.coord (f^[j] a) (f^[j] b) ∈ closedBall (0 : E × V) d :=
    mem_closedBall.mpr ((dist_zero_right _).trans_le ((hb _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hw := h a (f a) ((dist_self _).trans_lt hd) _ (he 0)
  have hl := P.lift a b (near 0)
  refine ⟨hl.1,(hb 0).trans (min_le_left _ _),hl.2,?_,?_⟩
  · have hi := (hw 0 (mem_closedBall_self hd.le)).1
    change dist (B.φ a (P.coord a b)) (B.φ a 0) ≤ B.A * dist (P.coord a b) 0 at hi
    rw [hl.1,B.center,dist_zero_right,dist_comm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (P.norm_le_horizontal a b near
      ((hb 0).trans ((min_le_right _ _).trans (min_le_right _ _)))) B.posA.le)
  · apply (hw _ (he 1)).2.mp
    change f (B.φ a (P.coord a b)) = B.φ (f a) (P.coord (f a) (f b))
    rw [hl.1,(P.lift (f a) (f b) (near 1)).1]

end OneSided.BlockCharts.StableModel
