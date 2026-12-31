module

public import OneSided.Patch
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A cutoff on a disk and its maximum over the fibers of a local map

The metric disk and the target leaf need not be subsets of a common vector
space. Strict differentiability is assumed only in centered charts. All
branches below are local inverses of the same map. The transported cutoff is
defined before the branch partition, independently of any uniform derivative
bound or multiplicity.
-/

@[expose] public section

open Metric Set Filter Topology Function
open scoped NNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y]

/-- Smooth inputs on the source disk. The coordinate derivative is taken
in the given charts, with target chart depending only on the image point.
The cutoff has compact support in the open disk. The constants 3 and 9/8
leave slack for the inverse-branch Lipschitz bound. -/
structure SmoothDisk (d : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : S) (r : ℝ) (f : S → Y) where
  radius : 0 < r
  dim : Module.finrank ℝ E = d
  frame : (Fin d → ℝ) ≃L[ℝ] E
  src : S → OpenPartialHomeomorph E S
  dst : Y → OpenPartialHomeomorph Y E
  source : ∀ u ∈ closedBall x r, 0 ∈ (src u).source ∧ src u 0 = u
  target : ∀ y, y ∈ (dst y).source ∧ dst y y = 0
  metric : ∀ y, ∃ U ∈ 𝓝 y, LipschitzOnWith (9/8) (dst y) U
  cont : ContinuousOn f (closedBall x r)
  T : S → E ≃L[ℝ] E
  deriv : ∀ u ∈ closedBall x r, HasStrictFDerivAt (dst (f u) ∘ f ∘ src u)
    (T u).toContinuousLinearMap 0
  χ : S → ℝ
  upper : ∀ u, χ u ≤ 1
  one : ∀ u ∈ closedBall x (r/2), χ u = 1
  support : closure {u | 0 < χ u} ⊆ ball x r
  grad : S → E →L[ℝ] ℝ
  smooth : ∀ u ∈ closedBall x r, HasStrictFDerivAt (χ ∘ src u) (grad u) 0
  slope : ∀ u ∈ closedBall x r, ‖grad u‖ ≤ 3 / r

namespace SmoothDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} {x : S} {r : ℝ} {f : S → Y} (P : SmoothDisk d E x r f)

/-- The charts used by the critical energy measure. -/
noncomputable def chart (y : Y) : (Fin d → ℝ) → Y := (P.dst y).symm ∘ P.frame

theorem chart_zero (y : Y) : P.chart y 0 = y := by
  rw [chart, comp_apply, map_zero, ← (P.target y).2, (P.dst y).left_inv (P.target y).1]

/-- A fiberwise maximum with a default value of zero. -/
noncomputable def cutoff (y : Y) : ℝ :=
  sSup (insert 0 (P.χ '' (closedBall x r ∩ f ⁻¹' {y})))

private theorem bdd (y : Y) : 1 ∈ upperBounds (insert 0 (P.χ '' (closedBall x r ∩ f ⁻¹' {y}))) := by
  rintro _ (rfl | ⟨u,_,rfl⟩)
  · exact zero_le_one
  exact P.upper u

theorem nonneg (y : Y) : 0 ≤ P.cutoff y :=
  le_csSup ⟨1,P.bdd y⟩ (mem_insert _ _)

theorem le_cutoff {u : S} (hu : u ∈ closedBall x r) : P.χ u ≤ P.cutoff (f u) :=
  le_csSup ⟨1,P.bdd (f u)⟩ (mem_insert_of_mem _ ⟨u,⟨hu,rfl⟩,rfl⟩)

theorem core (y : Y) (hy : y ∈ f '' closedBall x (r/2)) : P.cutoff y = 1 := by
  obtain ⟨u,hu,rfl⟩ := hy
  apply le_antisymm (csSup_le (insert_nonempty _ _) (P.bdd _))
  exact (P.one u hu).symm.trans_le (P.le_cutoff (closedBall_subset_closedBall
    (half_le_self P.radius.le) hu))

theorem outside (y : Y) (hy : y ∉ f '' closedBall x r) : P.cutoff y = 0 := by
  refine le_antisymm (csSup_le (insert_nonempty _ _) ?_) (P.nonneg y)
  rintro _ (rfl | ⟨u,⟨hu,he⟩,rfl⟩)
  · exact le_rfl
  exact (hy ⟨u,hu,he⟩).elim

theorem continuous_cut : ContinuousOn P.χ (closedBall x r) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have h := (P.smooth u hu).hasFDerivAt.continuousAt
  rw [ContinuousAt, comp_apply, (P.source u hu).2, ← Filter.tendsto_map'_iff,
    (P.src u).map_nhds_eq (P.source u hu).1, (P.source u hu).2] at h
  exact h

/-- Every positive maximum comes from the compact support of the source cutoff. -/
theorem active [ProperSpace S] {y : Y} (h : 0 < P.cutoff y) :
    ∃ u ∈ closure {u | 0 < P.χ u}, f u = y ∧ P.χ u = P.cutoff y := by
  have hc : IsCompact (closedBall x r ∩ f ⁻¹' {y}) :=
    (isCompact_closedBall x r).of_isClosed_subset
      (P.cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hm : P.cutoff y ∈ insert 0 (P.χ '' (closedBall x r ∩ f ⁻¹' {y})) :=
    ((hc.image_of_continuousOn (P.continuous_cut.mono inter_subset_left)).insert 0).sSup_mem
      (insert_nonempty _ _)
  rcases hm with h₀ | ⟨u,⟨_,he⟩,hu⟩
  · exact (h.ne h₀.symm).elim
  exact ⟨u,subset_closure (h.trans_eq hu.symm),he,hu⟩

include P in
/-- At each interior point there is a genuine inverse branch on the
original spaces. Its formula agrees with the disk map on an open set. -/
theorem local_inverse [FiniteDimensional ℝ E] {u : S} (hu : u ∈ ball x r) :
    ∃ e : OpenPartialHomeomorph S Y, ∃ V : Set S, IsOpen V ∧ u ∈ V ∧
      V ⊆ e.source ∧ V ⊆ ball x r ∧ EqOn e f V := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hu' := ball_subset_closedBall hu
  let s := P.src u
  let t := P.dst (f u)
  let j := (P.deriv u hu').toOpenPartialHomeomorph _
  let e := (s.symm.trans j).trans t.symm
  have hs : u ∈ s.target := by
    simpa only [s, (P.source u hu').2] using (P.src u).map_source (P.source u hu').1
  have hz : s.symm u = 0 := by
    have h := (P.src u).left_inv (P.source u hu').1
    rwa [(P.source u hu').2] at h
  have he : u ∈ e.source := by
    unfold e
    rw [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · rw [mem_preimage, hz]
      exact (P.deriv u hu').mem_toOpenPartialHomeomorph_source
    · change t (f (s (s.symm u))) ∈ t.target
      rw [s.right_inv hs]
      exact t.map_source (P.target _).1
  have hf := (P.cont u hu').continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hu) ball_subset_closedBall)
  have eq : e =ᶠ[𝓝 u] f := by
    filter_upwards [s.eventually_right_inverse hs,
      hf.eventually (t.open_source.eventually_mem (P.target _).1)] with w hw ht
    change t.symm (t (f (s (s.symm w)))) = f w
    rw [hw, t.left_inv ht]
  exact ⟨e, e.source ∩ ball x r ∩ interior {w | e w = f w},
    (e.open_source.inter isOpen_ball).inter isOpen_interior,
    ⟨⟨he,hu⟩,mem_interior_iff_mem_nhds.mpr eq⟩,fun _ h => h.1.1,fun _ h => h.1.2,
    fun _ h => interior_subset h.2⟩

end SmoothDisk
end OneSided
