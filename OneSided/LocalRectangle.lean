module

public import OneSided.IntrinsicBoxes
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# A continuous bracket in intrinsic coordinates

The two leaf distances need only have closed sublevel sets. The bracket
is continuous on a closed neighborhood of the diagonal by uniqueness
and compactness of the ambient space.
-/

@[expose] public section

open Function Metric Set
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- The first input supplies the stable leaf, the second the unstable leaf. -/
structure LocalRectangle (A : PathAtlas g) (U : PathAtlas g.symm) where
  r : ℝ
  ε : ℝ
  r_pos : 0 < r
  pos : 0 < ε
  small : 2 * r ≤ A.γ
  meet : M → M → M
  spec : ∀ x y, dist x y ≤ ε → Reach g A.θ r x (meet x y) ∧
    Reach g.symm U.θ r y (meet x y)
  continuous : ContinuousOn (fun p : M × M => meet p.1 p.2) {p | dist p.1 p.2 ≤ ε}

namespace LocalRectangle

variable {A : PathAtlas g} {U : PathAtlas g.symm}

private theorem core {V : PathAtlas g} {r : ℝ} {x z : M} (h : Reach g V.θ r x z) :
    z ∈ orbitCore g r x :=
  fun n => (h.symm.estimate n).trans
    (mul_le_of_le_one_left h.nonneg (pow_le_one₀ V.nonneg V.lt.le))

/-- The radius bounds both legs, so two such points must coincide. -/
theorem unique {r : ℝ} (hr : 2 * r ≤ A.γ) {x y z w : M}
    (hz : Reach g A.θ r x z ∧ Reach g.symm U.θ r y z)
    (hw : Reach g A.θ r x w ∧ Reach g.symm U.θ r y w) : z = w :=
  bracket_subsingleton A.toOrbitRates.expansive hr x y
    ⟨core (V := A) hz.1, core (V := U) hz.2⟩ ⟨core (V := A) hw.1, core (V := U) hw.2⟩

theorem eq_of_reach (B : LocalRectangle A U) {x y z : M} (h : dist x y ≤ B.ε)
    (hs : Reach g A.θ B.r x z) (hu : Reach g.symm U.θ B.r y z) : B.meet x y = z :=
  unique (U := U) B.small (B.spec _ _ h) ⟨hs,hu⟩

variable [CompactSpace M]

private theorem cont {r ε : ℝ} (hr : 2 * r ≤ A.γ) {f : M → M → M}
    (h : ∀ x y, dist x y ≤ ε → Reach g A.θ r x (f x y) ∧ Reach g.symm U.θ r y (f x y)) :
    ContinuousOn (fun p : M × M => f p.1 p.2) {p | dist p.1 p.2 ≤ ε} := by
  let D := {p : M × M | dist p.1 p.2 ≤ ε}
  let a (p : D) := f p.val.1 p.val.2
  suffices Continuous a from continuousOn_iff_continuous_domRestrict.mpr this
  apply continuous_of_isClosed_graph
  have he : a.graph = {p : D × M | Reach g A.θ r p.1.val.1 p.2} ∩
      {p : D × M | Reach g.symm U.θ r p.1.val.2 p.2} := by
    ext ⟨p,z⟩
    change a p = z ↔ Reach g A.θ r p.val.1 z ∧ Reach g.symm U.θ r p.val.2 z
    have hp := h _ _ p.property
    exact ⟨fun e => e ▸ (show Reach g A.θ r p.val.1 (a p) ∧
      Reach g.symm U.θ r p.val.2 (a p) from hp), fun hz => unique (U := U) hr hp hz⟩
  rw [he]
  have hc : Continuous (fun p : D × M => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((reach_closed g A.θ).preimage
    (continuous_const.prodMk (hc.fst.prodMk continuous_snd))).inter
      ((reach_closed g.symm U.θ).preimage
        (continuous_const.prodMk (hc.snd.prodMk continuous_snd)))

/-- The common intrinsic radius can be prescribed below half the
expansivity scale. The ambient radius is then chosen by shadowing. -/
theorem exists_radius (A : PathAtlas g) (U : PathAtlas g.symm)
    (hs : Dynamics.HasTwoSidedShadowing g) {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ A.γ) :
    ∃ B : LocalRectangle A U, B.r = r := by
  classical
  obtain ⟨d,hd,h⟩ := A.small_intersections U hs hr hr
  have ex (x y : M) : ∃ w, dist x y ≤ d/2 →
      Reach g A.θ r x w ∧ Reach g.symm U.θ r y w := by
    by_cases hc : dist x y ≤ d/2
    · obtain ⟨w,⟨hw,hw'⟩,hu,hu'⟩ := h x y (hc.trans_lt (half_lt_self hd))
      exact ⟨w,fun _ => ⟨(A.realizes hw).mono A.nonneg hw'.le,
        (U.realizes hu).mono U.nonneg hu'.le⟩⟩
    exact ⟨x,fun hxy => (hc hxy).elim⟩
  choose f hf using ex
  exact ⟨⟨r,d/2,hr,half_pos hd,hr',f,hf,cont (U := U) hr' hf⟩,rfl⟩

theorem exists_small (A : PathAtlas g) (U : PathAtlas g.symm)
    (hs : Dynamics.HasTwoSidedShadowing g) {R : ℝ} (hR : 0 < R) :
    ∃ B : LocalRectangle A U, B.r < R := by
  obtain ⟨B,hB⟩ := exists_radius A U hs
    (lt_min (half_pos hR) (half_pos A.radius_pos)) (by linarith [min_le_right (R/2) (A.γ/2)])
  exact ⟨B,hB.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hR))⟩

end LocalRectangle
end OneSided
