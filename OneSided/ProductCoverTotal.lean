module

public import OneSided.ProductCoverMetric
public import OneSided.ProductCoverSimplyConnected

/-!
# A metric universal cover

The type Total carries the lifted path metric. Its coordinate map to
the product is a homeomorphism. Polynomial control in both orientations
bounds a closed ball inside a compact product of slice balls, giving
properness without any comparison to a fixed auxiliary product norm.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm}

/-- Product coordinates, with the ambient metric lifted from M. -/
structure Total (h : Continuation A U) (hs : Dynamics.HasTwoSidedShadowing g) (x : M) where
  plane : Plane A U x

namespace Total

variable {h : Continuation A U} {hs : Dynamics.HasTwoSidedShadowing g} {x : M}

noncomputable instance : MetricSpace (Total h hs x) :=
  MetricSpace.induced plane (fun a b he => by cases a; cases b; exact congrArg mk he) (h.liftedMetric hs x)

theorem dist_eq (e w : Total h hs x) :
    dist e w = length (h.project x) e.plane w.plane := rfl

variable (h hs x) in
noncomputable def coords : Total h hs x ≃ₜ Plane A U x where
  toFun := plane
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

noncomputable def proj (e : Total h hs x) : M := h.project x e.plane

theorem projected (e w : Total h hs x) : dist e.proj w.proj ≤ dist e w :=
  (h.finite hs x).lower e.plane w.plane

variable (h hs x) in
theorem universal [PreconnectedSpace M] (hb : SimplyConnectedBasis M) :
    Surjective (proj : Total h hs x → M) ∧ IsCoveringMap (proj : Total h hs x → M) ∧
      SimplyConnectedSpace (Total h hs x) := by
  obtain ⟨ho,hc⟩ := h.covering hs x
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  exact ⟨ho.comp (coords h hs x).surjective,hc.comp_homeomorph (coords h hs x),
    (coords h hs x).toHomotopyEquiv.simplyConnectedSpace_iff.mpr (planeSimplyConnected hb B x)⟩

def meet (e w : Total h hs x) : Total h hs x := ⟨bracket e.plane w.plane⟩

theorem continuous_meet :
    Continuous (fun p : Total h hs x × Total h hs x => p.1.meet p.2) :=
  (coords h hs x).symm.continuous.comp ((continuous_bracket x).comp
    (((coords h hs x).continuous.comp continuous_fst).prodMk
      ((coords h hs x).continuous.comp continuous_snd)))

noncomputable def ds (e w : Total h hs x) : ℝ := h.ds e.plane w.plane
noncomputable def du (e w : Total h hs x) : ℝ := h.du e.plane w.plane

theorem ds_nonneg (e w : Total h hs x) : 0 ≤ e.ds w := dist_nonneg

theorem du_nonneg (e w : Total h hs x) : 0 ≤ e.du w := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  rw [du,h.du_eq B]
  exact dist_nonneg

variable (h hs) {r : ℝ}

theorem polynomial (hr : 0 < r) (Q : Quantitative A U r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ {x : M} (e w : Total h hs x),
      dist e w ≤ e.du (e.meet w) + w.ds (e.meet w) ∧
      e.du (e.meet w) + w.ds (e.meet w) ≤ C * (1 + dist e w) ^ q := by
  obtain ⟨C,q,hC,hq,H⟩ := h.polynomial_length hs hr Q
  exact ⟨C,q,hC,hq,fun {_} e w => H e.plane w.plane⟩

theorem proper (hr : 0 < r) (Q : Quantitative A U r) (x : M) :
    ProperSpace (Total h hs x) := by
  obtain ⟨C,q,hC,hq,H⟩ := h.polynomial_length hs hr Q
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  constructor
  intro e R
  let K := C * (1+R)^q
  let F := h.horizontal e.plane.2
  let G := h.upright B e.plane.1
  let V := F.symm '' closedBall (F e.plane.1) K
  let W := G.symm '' closedBall (G e.plane.2) K
  have hv : IsCompact V := (isCompact_closedBall _ _).image F.symm.continuous
  have hw : IsCompact W := (isCompact_closedBall _ _).image G.symm.continuous
  apply ((hv.prod hw).image (coords h hs x).symm.continuous).of_isClosed_subset isClosed_closedBall
  intro w hw'
  have bound (a b : Total h hs x) (hab : dist a b ≤ R) : a.du b + b.ds a ≤ K :=
    (H a.plane b.plane).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity : 0 ≤ 1 + dist a b) (add_le_add le_rfl hab) hq.le) hC.le)
  have hR := mem_closedBall.mp hw'
  have hd : e.ds w ≤ K := (le_add_of_nonneg_left (w.du_nonneg e)).trans (bound w e hR)
  have hu : e.du w ≤ K := (le_add_of_nonneg_right (w.ds_nonneg e)).trans
    (bound e w ((dist_comm _ _).trans_le hR))
  refine ⟨w.plane,⟨⟨F w.plane.1,?_,F.symm_apply_apply _⟩,
    ⟨G w.plane.2,?_,G.symm_apply_apply _⟩⟩,rfl⟩
  · exact mem_closedBall.mpr ((dist_comm _ _).trans_le hd)
  · exact mem_closedBall.mpr ((dist_comm _ _).trans_le hu)

end Total
end OneSided.ProductCover
