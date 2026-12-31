module

public import OneSided.ProductCoverContinuation
public import OneSided.ProductCoverProjection

/-!
# The two intrinsic distances on the covering

The bracket is coordinate exchange. Both leg lengths are taken after
applying the corresponding slice homeomorphism. Transport estimates
for arbitrary starting points reduce to the centered estimate by
comparison on a segment. A section and uniqueness of lifts give the
uniform small-leg estimate for short projected subarcs.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x y : M} {r : ℝ}

/-- Recenter a global transport at any point. The estimate only
requires the point and the short segment joining it to the center. -/
theorem Move.compare (F : Move A U x y) (p q : OrbitLeaf A x)
    (E : Endpoint A U p.pt (F.map p).pt r) (hq : dist p q ≤ r) :
    (E.map ((Move.rebase U p).map q)).pt = (F.map q).pt := by
  obtain ⟨γ,hγ,h₀,h₁,h⟩ := segment p q
  let i := Move.rebase U p
  have hq' : dist q p ≤ r := (dist_comm _ _).trans_le hq
  have hs := E.along (i.cont.comp hγ) (fun t => (h t).trans hq')
  have ht := bounds (F.cont.comp hγ) (F.tracks.comp hγ)
  have e := transport_eq_of_agree A.toOrbitRates.expansive hs ht (z := 0)
    (by simp only [comp_apply,h₀]; exact E.center)
  simpa only [comp_apply,h₁] using congrFun e 1

theorem Quantitative.moves (Q : Quantitative A U r) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : M} (F : Move A U x y) (p q : OrbitLeaf A x),
      dist p q ≤ r → dist (F.map p) (F.map q) ≤ K * (1 + U.leafDist p.pt (F.map p).pt) ^ ε := by
  obtain ⟨K,hK,H⟩ := Q ε he
  refine ⟨K,hK,?_⟩
  intro x y F p q hq
  obtain ⟨E,hE⟩ := H _ _ (F.tracks.point p)
  let z := (Move.rebase U p).map q
  have hz : z ∈ closedBall (OrbitLeaf.center A p.pt) r :=
    mem_closedBall.mpr ((dist_comm q p).trans_le hq)
  have hh := hE z hz
  rw [dist_comm] at hh
  change A.leafDist (F.map p).pt (E.map z).pt ≤ _ at hh
  rw [show (E.map z).pt = _ from F.compare p q E hq] at hh
  exact hh

/-- Unique point on the vertical through e and horizontal through w. -/
def bracket (e w : Plane A U x) : Plane A U x := (e.1,w.2)

omit [CompactSpace M] in
theorem bracket_unique (e w : Plane A U x) :
    ∃! v : Plane A U x, v.1 = e.1 ∧ v.2 = w.2 :=
  ⟨bracket e w,⟨rfl,rfl⟩,fun _ h => Prod.ext h.1 h.2⟩

theorem continuous_bracket (x : M) :
    Continuous (fun p : Plane A U x × Plane A U x => bracket p.1 p.2) :=
  continuous_fst.fst.prodMk continuous_snd.snd

namespace Continuation

variable (h : Continuation A U)

/-- Stable length from e to the bracket [w,e]. -/
noncomputable def ds (e w : Plane A U x) : ℝ :=
  dist (h.horizontal e.2 e.1) (h.horizontal e.2 w.1)

/-- Unstable length from e to the bracket [e,w]. -/
noncomputable def du (e w : Plane A U x) : ℝ :=
  U.leafDist (h.project x e) (h.project x (bracket e w))

theorem du_eq (B : LocalRectangle A U) (e w : Plane A U x) :
    h.du e w = dist (h.upright B e.1 e.2) (h.upright B e.1 w.2) := rfl

theorem legs (Q : Quantitative A U r) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : M} (e w v : Plane A U x), h.ds e w ≤ r →
      dist (h.horizontal v.2 e.1) (h.horizontal v.2 w.1) ≤ K * (1 + h.du e v) ^ ε := by
  obtain ⟨K,hK,H⟩ := Q.moves he
  refine ⟨K,hK,?_⟩
  intro x e w v hw
  let F := Move.through h (OrbitLeaf.center A x) e.2
  let T := Move.through h (OrbitLeaf.center A x) v.2
  have H' := H ((F.reverse h).trans T) (F.map e.1) (F.map w.1) hw
  simp only [Move.trans,comp_apply,F.reverse_left h _] at H'
  exact H'

/-- Any path staying inside the base box lies on the section selected
by its initial value. This uses the entire subarc. -/
theorem local_legs (B D : LocalRectangle A U) (hd : D.r ≤ B.stepSize)
    {γ : I → Plane A U x} (hc : Continuous γ) {a b : I}
    (hs : ∀ t ∈ uIcc a b, dist (h.project x (γ t)) (h.project x (γ a)) < D.ε) :
    h.ds (γ a) (γ b) ≤ D.r ∧ h.du (γ a) (γ b) ≤ D.r := by
  let S := h.sections B D hd x
  let p := h.project x
  have hv : MapsTo (p ∘ γ) (uIcc a b) (ball (p (γ a)) S.radius) :=
    fun _ ht => mem_ball.mpr (hs _ ht)
  have H := (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn S.localHomeo.isLocallyInjective
    isPreconnected_uIcc ((S.continuous (γ a)).comp (S.cont.comp hc).continuousOn hv)
    hc.continuousOn (fun _ ht => S.right _ _ (hv ht)) left_mem_uIcc (S.center (γ a))
  have he : h.lift B D (γ a) (p (γ b)) = γ b := H right_mem_uIcc
  have hab := (hs b right_mem_uIcc).le
  have hba := (dist_comm _ _).le.trans hab
  constructor
  · have e := congrArg (fun w => h.horizontal (γ a).2 w.1) he
    change h.horizontal (γ a).2 ((h.horizontal (γ a).2).symm _) = _ at e
    rw [Homeomorph.apply_symm_apply] at e
    rw [ds,← e]
    exact (D.through_spec hba).1
  · have e := congrArg (fun w => h.upright B (γ a).1 w.2) he
    change h.upright B (γ a).1 ((h.upright B (γ a).1).symm _) = _ at e
    rw [Homeomorph.apply_symm_apply] at e
    rw [h.du_eq B,← e]
    apply OrbitLeaf.dist_le
    rw [cross_pt D _ hab]
    exact (D.spec _ _ hab).2

end Continuation
end OneSided.ProductCover
