module

public import OneSided.ProductCoverLength
public import OneSided.ProductCoverPolynomial
public import Mathlib.Topology.Order.Monotone

/-!
# The lifted metric and Proposition 7.2

Concatenate two intrinsic minimizing paths to see that every pair of
points can be joined with finite projected length. The covering
topology coincides with the resulting metric topology by the small
rectangles. The estimate along arbitrary arcs descends to the infimum,
with the same exponent and multiplicative constant.
-/

@[expose] public section

open Function Filter Metric Set Topology
open scoped unitInterval
namespace OneSided.ProductCover.Continuation

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x : M} (h : Continuation A U)

/-- Lift an unstable segment by the inverse of the vertical slice. -/
theorem vertical_cost (B : LocalRectangle A U) (e w : Plane A U x) :
    LiftCost (h.project x) e (bracket e w) (h.du e w) := by
  let T := h.upright B e.1
  obtain ⟨γ,hγ⟩ := (OrbitLeaf.segments U e.1.pt).radial (T w.2) (T e.2)
  rw [h.du_eq B]
  refine ⟨dist_nonneg,fun t => (e.1,T.symm (γ t)),continuous_const.prodMk
    (T.symm.continuous.comp hγ.lip.continuous),?_,?_,?_⟩
  · simp only [hγ.start,T.symm_apply_apply]
  · change (e.1,T.symm (γ (dist (T e.2) (T w.2)))) = _
    rw [hγ.stop le_rfl,T.symm_apply_apply]
    rfl
  intro s t
  change dist (T (T.symm (γ s))).pt (T (T.symm (γ t))).pt ≤ _
  rw [T.apply_symm_apply,T.apply_symm_apply]
  exact ((γ s).ambient_le (γ t)).trans (by simpa using hγ.lip.dist_le_mul s t)

/-- Lift a stable segment by the inverse of the horizontal slice. -/
theorem horizontal_cost (e w : Plane A U x) :
    LiftCost (h.project x) e (bracket w e) (h.ds e w) := by
  let T := h.horizontal e.2
  obtain ⟨γ,hγ⟩ := (OrbitLeaf.segments A e.2.pt).radial (T w.1) (T e.1)
  refine ⟨dist_nonneg,fun t => (T.symm (γ t),e.2),
    (T.symm.continuous.comp hγ.lip.continuous).prodMk continuous_const,?_,?_,?_⟩
  · simp only [hγ.start,T.symm_apply_apply]
  · change (T.symm (γ (dist (T e.1) (T w.1))),e.2) = _
    rw [hγ.stop le_rfl,T.symm_apply_apply]
    rfl
  intro s t
  change dist (T (T.symm (γ s))).pt (T (T.symm (γ t))).pt ≤ _
  rw [T.apply_symm_apply,T.apply_symm_apply]
  exact ((γ s).ambient_le (γ t)).trans (by simpa using hγ.lip.dist_le_mul s t)

theorem bracket_cost (B : LocalRectangle A U) (e w : Plane A U x) :
    LiftCost (h.project x) e w (h.du e w + h.ds w e) :=
  (h.vertical_cost B e w).add (h.horizontal_cost w e).symm

theorem finite (hs : Dynamics.HasTwoSidedShadowing g) (x : M) :
    FiniteLength (h.project x) := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  exact fun e w => ⟨_,h.bracket_cost B e w⟩

/-- Smallness in the covering topology implies small lifted distance.
The size of the local chart in the original product coordinates can
depend on the chosen lift. -/
theorem small_length (hs : Dynamics.HasTwoSidedShadowing g) (e : Plane A U x)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w in 𝓝 e, length (h.project x) e w < ε := by
  obtain ⟨B,hB⟩ := LocalRectangle.exists_small A U hs (half_pos hε)
  filter_upwards [h.sides B e] with w hw
  have hu : h.du e w ≤ B.r := by
    rw [h.du_eq B,dist_comm]
    exact hw.2.trans B.step_le
  have hv : h.ds w e ≤ B.r :=
    OrbitLeaf.dist_le _ _ (h.rectangle B e w hw.1 hw.2).2.2.1.symm
  exact (h.bracket_cost B e w).upper.trans_lt
    ((add_le_add hu hv).trans_lt ((add_lt_add hB hB).trans_eq (add_halves _)))

noncomputable def uniformSections (hs : Dynamics.HasTwoSidedShadowing g) (x : M) :
    Sections (h.project x) :=
  let B := (LocalRectangle.exists_small A U hs zero_lt_one).choose
  let F := LocalRectangle.exists_small A U hs B.step_pos
  h.sections B F.choose F.choose_spec.le x

/-- Use this metric locally when taking ambient distances upstairs.
The product topology is retained definitionally. -/
@[instance_reducible] noncomputable def liftedMetric
    (hs : Dynamics.HasTwoSidedShadowing g) (x : M) : MetricSpace (Plane A U x) :=
  (h.uniformSections hs x).pathMetric (h.finite hs x) (h.small_length hs)

theorem lifted_dist (hs : Dynamics.HasTwoSidedShadowing g) (e w : Plane A U x) :
    @dist _ (h.liftedMetric hs x).toDist e w = length (h.project x) e w := rfl

variable {h}

theorem arc_of_cost {e w : Plane A U x} {D : ℝ} (H : LiftCost (h.project x) e w D) :
    ∃ γ : I → Plane A U x, h.Arc γ D ∧ γ 0 = e ∧ γ 1 = w := by
  obtain ⟨hD,γ,hγ,h₀,h₁,speed⟩ := H
  refine ⟨fun t => γ (D*t),⟨hγ.comp (continuous_const.mul continuous_subtype_val),hD,?_⟩,
    by simpa using h₀,by simpa using h₁⟩
  intro s t
  apply (speed _ _).trans_eq
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hD]

variable (h) {r : ℝ}

/-- The estimate in projected path distance with uniform constants.
The lower bound comes from the path through the bracket itself. -/
theorem polynomial_length (hs : Dynamics.HasTwoSidedShadowing g)
    (hr : 0 < r) (Q : Quantitative A U r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ {x : M} (e w : Plane A U x),
      length (h.project x) e w ≤ h.du e w + h.ds w e ∧
      h.du e w + h.ds w e ≤ C * (1 + length (h.project x) e w) ^ q := by
  obtain ⟨C,q,hC,hq,H⟩ := h.polynomial_along hs hr Q
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  refine ⟨C,q,hC,hq,?_⟩
  intro x e w
  refine ⟨(h.bracket_cost B e w).upper,?_⟩
  let V := {D : ℝ | h.du e w + h.ds w e ≤ C * (1 + D) ^ q}
  have hc : IsClosed V := isClosed_le continuous_const
    (continuous_const.mul ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hq.le)))
  have hsub : {D | LiftCost (h.project x) e w D} ⊆ V := by
    intro D hD
    obtain ⟨γ,hγ,h₀,h₁⟩ := arc_of_cost hD
    simpa only [V,mem_ofPred_eq,h₀,h₁] using H hγ 0 1
  exact closure_minimal hsub hc (csInf_mem_closure (h.finite hs x e w)
    ⟨0,fun _ ht => ht.1⟩)

/-- Proposition 7.2 in the lifted metric. -/
theorem polynomial_global_product (hs : Dynamics.HasTwoSidedShadowing g)
    (hr : 0 < r) (Q : Quantitative A U r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ x : M, ∀ e w : Plane A U x,
      h.du e w + h.ds w e ≤ C * (1 + @dist _ (h.liftedMetric hs x).toDist e w) ^ q := by
  obtain ⟨C,q,hC,hq,H⟩ := h.polynomial_length hs hr Q
  exact ⟨C,q,hC,hq,fun _ e w => (H e w).2⟩

end OneSided.ProductCover.Continuation
