module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common radius for transitions near the graph of the dynamics

The model spaces need not be locally compact. The only compact set used
to choose the radius is the graph `(x, g x, 0, 0)` over the base.
The derivative need not have continuous matrices in the chosen frames.
It suffices for the error relative to the chosen block maps to tend to
zero along this graph.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal
namespace OneSided

variable {M : Type*} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}

/-- A relation valid near every point of the graph holds at a common
positive scale for all base points and both closed coordinate disks. -/
theorem uniform_blocks {E : Type*} [MetricSpace E] [Zero E]
    {P : M → M → E → E → Prop}
    (h : ∀ x, ∀ᶠ t : M × M × E × E in 𝓝 (x, g x, 0, 0), P t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∃ R > (0 : ℝ), ∀ x y, dist (g x) y < R →
      ∀ z ∈ closedBall (0 : E) R, ∀ w ∈ closedBall (0 : E) R, P x y z w := by
  let i (x : M) : M × M × E × E := (x, g x, 0, 0)
  let V := {t : M × M × E × E | P t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hi : Continuous i := continuous_id.prodMk
    (g.continuous.prodMk (continuous_const.prodMk continuous_const))
  have hV : range i ⊆ interior V := by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨R,hR,hsub⟩ := (isCompact_range hi).exists_cthickening_subset_open isOpen_interior hV
  refine ⟨R,hR,fun x y hxy z hz w hw => ?_⟩
  have hd : dist (x,y,z,w) (i x) ≤ R := max_le ((dist_self x).trans_le hR.le)
    (max_le ((dist_comm _ _).trans_le hxy.le) (max_le (mem_closedBall.mp hz) (mem_closedBall.mp hw)))
  exact interior_subset (hsub (mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x) hd))

/-- Choose the error tolerance first. Knowing the derivative and chart
relation only near the exact steps then suffices for one uniform radius.
The comparison block `T x y` may depend on both centers. -/
theorem uniform_derivative_blocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : M → M → E → E} {D : M → M → E → E →L[ℝ] E} {T : M → M → E →L[ℝ] E}
    {P : M → M → E → E → Prop} {b : ℝ≥0} (hb : 0 < b)
    (hd : ∀ x, ∀ᶠ t : M × M × E in 𝓝 (x, g x, 0),
      HasFDerivAt (ψ t.1 t.2.1) (D t.1 t.2.1 t.2.2) t.2.2)
    (herr : ∀ x, Tendsto (fun t : M × M × E => ‖D t.1 t.2.1 t.2.2 - T t.1 t.2.1‖)
      (𝓝 (x, g x, 0)) (𝓝 0))
    (hP : ∀ x, ∀ᶠ t : M × M × E × E in 𝓝 (x, g x, 0, 0), P t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∃ R > (0 : ℝ), ∀ x y, dist (g x) y < R →
      (∀ z ∈ closedBall (0 : E) R, HasFDerivWithinAt (ψ x y) (D x y z) (closedBall 0 R) z) ∧
      (∀ z ∈ closedBall (0 : E) R, ‖D x y z - T x y‖ ≤ b) ∧
      ∀ z ∈ closedBall (0 : E) R, ∀ w ∈ closedBall (0 : E) R, P x y z w := by
  let Q (x y : M) (z w : E) := HasFDerivAt (ψ x y) (D x y z) z ∧
    ‖D x y z - T x y‖ ≤ b ∧ P x y z w
  have near (x : M) : ∀ᶠ t : M × M × E × E in 𝓝 (x, g x, 0, 0),
      Q t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    have proj : Tendsto (fun t : M × M × E × E => (t.1,t.2.1,t.2.2.1))
        (𝓝 (x, g x, 0, 0)) (𝓝 (x, g x, 0)) :=
      (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).continuousAt
    filter_upwards [proj.eventually (hd x),
      ((herr x).comp proj).eventually_lt_const (NNReal.coe_pos.mpr hb), hP x] with t ht he hp
    exact ⟨ht, he.le, hp⟩
  obtain ⟨R,hR,h⟩ := uniform_blocks (P := Q) (g := g) near
  refine ⟨R,hR,fun x y hxy => ?_⟩
  have hh := h x y hxy
  exact ⟨fun z hz => (hh z hz z hz).1.hasFDerivWithinAt, fun z hz => (hh z hz z hz).2.1,
    fun z hz w hw => (hh z hz w hw).2.2⟩

end OneSided
