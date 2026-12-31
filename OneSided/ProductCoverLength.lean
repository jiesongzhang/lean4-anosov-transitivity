module

public import OneSided.Radial
public import Mathlib.Topology.Order.IntermediateValue
public import OneSided.ProductCoverSections
public import Mathlib.Topology.Order.OrderClosed

/-!
# The lifted path distance

An admissible path is continuous upstairs and has unit speed bound
downstairs. Its time parameter runs over the real line, so reversal,
translation and concatenation do not require dividing by a speed.
Use local sections to separate the fibers in the infimum metric.
-/

@[expose] public section

open Function Filter Metric Set Topology
namespace OneSided.ProductCover

variable {E M : Type*} [MetricSpace E] [MetricSpace M] {p : E → M}
  {x y z : E} {D T : ℝ}

/-- Time budget for joining two lifts. -/
def LiftCost (p : E → M) (x y : E) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x ∧ γ D = y ∧
    ∀ s t, dist (p (γ s)) (p (γ t)) ≤ dist s t

/-- The distance induced by the projected path lengths. -/
noncomputable def length (p : E → M) (x y : E) := sInf {D | LiftCost p x y D}

def FiniteLength (p : E → M) : Prop := ∀ x y, {D | LiftCost p x y D}.Nonempty

namespace LiftCost

theorem refl (p : E → M) (x : E) : LiftCost p x x 0 :=
  ⟨le_rfl,fun _ => x,continuous_const,rfl,rfl,fun _ _ => by simp⟩

theorem lower (h : LiftCost p x y D) : dist (p x) (p y) ≤ D := by
  obtain ⟨hD,γ,_,h₀,h₁,hs⟩ := h
  simpa only [h₀,h₁,Real.dist_eq,sub_zero,abs_of_nonneg hD,dist_comm (p y)] using hs D 0

theorem symm (h : LiftCost p x y D) : LiftCost p y x D := by
  obtain ⟨hD,γ,hγ,h₀,h₁,hs⟩ := h
  refine ⟨hD,fun t => γ (D-t),hγ.comp (continuous_const.sub continuous_id),
    by simpa using h₁,by simpa using h₀,fun s t => ?_⟩
  exact (hs _ _).trans_eq (by simp only [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm])

theorem add (h : LiftCost p x y D) (k : LiftCost p y z T) : LiftCost p x z (D+T) := by
  obtain ⟨hD,γ,hγ,h₀,h₁,hs⟩ := h
  obtain ⟨hT,η,hη,h₂,h₃,ht⟩ := k
  let f := fun t => if t ≤ D then γ t else η (t-D)
  have left (s : ℝ) (hs' : s ≤ D) : f s = γ s := ite_eq_left hs'
  have right (s : ℝ) (hs' : D ≤ s) : f s = η (s-D) := by
    rcases hs'.eq_or_lt with h | h
    · rw [← h,left _ le_rfl,sub_self,h₁,h₂]
    · exact ite_eq_right h.not_ge
  have hc : Continuous f := by
    apply continuous_if_le continuous_id continuous_const hγ.continuousOn
      ((hη.comp (continuous_id.sub continuous_const)).continuousOn)
    intro s he
    change s = D at he
    simp [he,h₁,h₂]
  have step (s t : ℝ) (hst : s ≤ t) : dist (p (f s)) (p (f t)) ≤ dist s t := by
    by_cases h : t ≤ D
    · rw [left s (hst.trans h),left t h]
      exact hs _ _
    by_cases k : D ≤ s
    · rw [right s k,right t (k.trans hst)]
      exact (ht _ _).trans_eq (by rw [Real.dist_eq,Real.dist_eq,sub_sub_sub_cancel_right])
    have h' := (not_le.mp h).le
    have k' := (not_le.mp k).le
    rw [left s k',right t h']
    have h₁' := hs s D
    have h₂' := ht 0 (t-D)
    rw [h₁] at h₁'
    rw [h₂] at h₂'
    apply (dist_triangle _ (p y) _).trans
    apply (add_le_add h₁' h₂').trans
    rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm s D,abs_sub_comm (0 : ℝ),
      sub_zero,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr k'),abs_of_nonneg (sub_nonneg.mpr hst)]
    exact le_of_eq (by ring)
  refine ⟨add_nonneg hD hT,f,hc,(left _ hD).trans h₀,?_,?_⟩
  · rw [right _ (le_add_of_nonneg_right hT),add_sub_cancel_left,h₃]
  intro s t
  rcases le_total s t with e | e
  · exact step s t e
  rw [dist_comm,dist_comm s t]
  exact step t s e

theorem upper (h : LiftCost p x y D) : length p x y ≤ D :=
  csInf_le (show BddBelow {T | LiftCost p x y T} from ⟨0,fun _ h' => h'.1⟩) h

end LiftCost

namespace FiniteLength

variable (H : FiniteLength p)
include H

theorem lower (x y : E) : dist (p x) (p y) ≤ length p x y :=
  le_csInf (H x y) fun _ h => LiftCost.lower h

theorem nonneg (x y : E) : 0 ≤ length p x y := dist_nonneg.trans (H.lower x y)

theorem approx (h : length p x y < D) : ∃ T, LiftCost p x y T ∧ T < D :=
  exists_lt_of_csInf_lt (H x y) h

theorem self (x : E) : length p x x = 0 :=
  le_antisymm (LiftCost.refl p x).upper (H.nonneg _ _)

theorem comm (x y : E) : length p x y = length p y x := by
  have step (u v : E) : length p u v ≤ length p v u :=
    le_csInf (H v u) fun _ h => (LiftCost.symm h).upper
  exact le_antisymm (step x y) (step y x)

theorem triangle (x y z : E) : length p x z ≤ length p x y + length p y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (H x y)
  intro a ha
  rw [sub_le_iff_le_add',← sub_le_iff_le_add]
  apply le_csInf (H y z)
  exact fun _ hb => sub_le_iff_le_add'.mpr (LiftCost.add ha hb).upper

end FiniteLength

namespace Sections

variable (S : Sections p) (H : FiniteLength p)

/-- Short paths have no choice of sheet once the starting point is known. -/
theorem sheet_of_cost (h : LiftCost p x y D) (hD : D < S.radius) : S.lift x (p y) = y := by
  obtain ⟨hd,γ,hγ,h₀,h₁,hs⟩ := h
  have hv : MapsTo (p ∘ γ) (Icc 0 D) (ball (p x) S.radius) := by
    intro t ht
    have h' := hs t 0
    rw [h₀,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at h'
    exact mem_ball.mpr (h'.trans_lt (ht.2.trans_lt hD))
  have e := (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn S.localHomeo.isLocallyInjective
    isPreconnected_Icc ((S.continuous x).comp (S.cont.comp hγ).continuousOn hv)
    hγ.continuousOn (fun _ ht => S.right _ _ (hv ht)) (left_mem_Icc.mpr hd)
    (by simp only [comp_apply,h₀,S.center])
  simpa only [comp_apply,h₁] using e (right_mem_Icc.mpr hd)

include H in
theorem sheet (h : length p x y < S.radius) : S.lift x (p y) = y := by
  obtain ⟨_,hT,h'⟩ := H.approx h
  exact S.sheet_of_cost hT h'

include H S in
theorem eq_of_length_zero (h : length p x y = 0) : x = y := by
  have he : p x = p y := dist_le_zero.mp ((H.lower x y).trans_eq h)
  exact (S.center x).symm.trans ((congrArg (S.lift x) he).trans (S.sheet H (h.trans_lt S.pos)))

include H S in
theorem ball_basis (x : E) {V : Set E} (hV : V ∈ 𝓝 x) :
    ∃ ε > 0, ∀ y, length p x y < ε → y ∈ V := by
  have hc := (S.continuous x).continuousAt (ball_mem_nhds (p x) S.pos)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hc (show V ∈ 𝓝 (S.lift x (p x)) by
    rwa [S.center]))
  refine ⟨min δ S.radius,lt_min hδ S.pos,fun y hy => ?_⟩
  have e := S.sheet H (hy.trans_le (min_le_right _ _))
  rw [← e]
  exact hsub (mem_ball.mpr ((dist_comm _ _).trans_lt
    ((H.lower x y).trans_lt (hy.trans_le (min_le_left _ _)))))

/-- The topology is the given topology upstairs. Uniform continuity
of the chart inverses is not needed. -/
@[instance_reducible] noncomputable def pathMetric
    (small : ∀ x : E, ∀ ε > 0, ∀ᶠ y in 𝓝 x, length p x y < ε) : MetricSpace E :=
  MetricSpace.ofDistTopology (length p) H.self H.comm H.triangle
    (fun V => ⟨fun ho x hx => S.ball_basis H x (ho.mem_nhds hx),fun ht =>
      isOpen_iff_mem_nhds.mpr fun x hx => by
        obtain ⟨ε,hε,h⟩ := ht x hx
        exact (small x ε hε).mono h⟩) (fun _ _ => S.eq_of_length_zero H)

end Sections
end OneSided.ProductCover
