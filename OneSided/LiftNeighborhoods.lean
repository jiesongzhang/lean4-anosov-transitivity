module

public import OneSided.LiftPaths
public import OneSided.UniversalDeck

/-!
# Intrinsic segments give enough paths upstairs

A small rectangle supplies a common budget for both legs of a path
to each of its points. Thus interiors of projected-speed balls exhaust
the covering, with no comparison between transverse intrinsic metrics.
-/

@[expose] public section
open Function Set Metric Topology Filter
open scoped unitInterval
namespace OneSided.ProductCover
variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
   {A : PathAtlas g} {U : PathAtlas g.symm} {x : M}

theorem plane_locally_path (A : PathAtlas g) (U : PathAtlas g.symm) (x : M) :
    LocallyPathConnectedSpace (Plane A U x) := by
  apply LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
  rintro ⟨s,v⟩ r hr
  rw [← ball_prod_same]
  exact (leafBall_pathConnected s r hr).prod (leafBall_pathConnected v r hr)

/-- An intrinsic segment on a slice also gives the desired ambient estimate. -/
theorem projected_segment (s t : OrbitLeaf A x) :
    ∃ γ : I → OrbitLeaf A x, Continuous γ ∧ γ 0 = s ∧ γ 1 = t ∧
      ∀ a b, dist (γ a).pt (γ b).pt ≤ dist s t * dist a b := by
  obtain ⟨γ,hc,h0,h1,hd⟩ := OrbitLeaf.segments A x s t
  refine ⟨γ,hc,h0,h1,fun a b => ?_⟩
  have H (i j : I) (hij : i ≤ j) : dist (γ i).pt (γ j).pt ≤ dist s t * dist i j := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg
      (sub_nonneg.mpr (show (i : ℝ) ≤ j from hij))]
    exact ((γ i).ambient_le (γ j)).trans (hd i j hij)
  rcases le_total a b with ha | hb
  · exact H _ _ ha
  · rw [dist_comm,dist_comm a b]
    exact H _ _ hb

namespace Continuation
variable (h : Continuation A U) (B : LocalRectangle A U)

/-- Lift a horizontal segment by applying the inverse slice map. -/
theorem lift_horizontal (e w : Plane A U x) :
    bracket e w ∈ LiftBall (h.project x) w (h.ds w e) := by
  let H := h.horizontal w.2
  obtain ⟨γ,hc,h0,h1,hd⟩ := projected_segment (H w.1) (H e.1)
  refine ⟨fun a => (H.symm (γ a),w.2),(H.symm.continuous.comp hc).prodMk continuous_const,
    by simp [h0],by simp [h1,bracket],?_⟩
  intro a b
  change dist (H (H.symm (γ a))).pt (H (H.symm (γ b))).pt ≤ _
  rw [H.apply_symm_apply,H.apply_symm_apply]
  exact hd a b

include B

theorem lift_vertical (e w : Plane A U x) :
    bracket e w ∈ LiftBall (h.project x) e (h.du e w) := by
  let H := h.upright B e.1
  obtain ⟨γ,hc,h0,h1,hd⟩ := projected_segment (H e.2) (H w.2)
  refine ⟨fun a => (e.1,H.symm (γ a)),continuous_const.prodMk (H.symm.continuous.comp hc),
    by simp [h0],by simp [h1,bracket],?_⟩
  intro a b
  change dist (H (H.symm (γ a))).pt (H (H.symm (γ b))).pt ≤ _
  rw [H.apply_symm_apply,H.apply_symm_apply]
  exact hd a b

theorem lifted_path (o e : Plane A U x) : ∃ R : ℝ, 0 < R ∧ e ∈ LiftBall (h.project x) o R := by
  have hu : 0 ≤ h.du o e := by rw [h.du_eq B]; exact dist_nonneg
  have hs : 0 ≤ h.ds e o := dist_nonneg
  exact ⟨h.du o e + 1 + (h.ds e o + 1),by positivity,
    LiftBall.join (LiftBall.mono (h.lift_vertical B o e) (le_add_of_nonneg_right zero_le_one))
      (LiftBall.mono (LiftBall.symm (h.lift_horizontal o e)) (le_add_of_nonneg_right zero_le_one))
      (by positivity) (by positivity)⟩

theorem lifted_local (e : Plane A U x) : LiftBall (h.project x) e (B.stepSize + B.r) ∈ 𝓝 e := by
  filter_upwards [h.sides B e] with w hw
  have hv : h.du e w ≤ B.stepSize := by rw [h.du_eq B,dist_comm]; exact hw.2
  have hs : h.ds w e ≤ B.r := OrbitLeaf.dist_le _ _ (h.rectangle B e w hw.1 hw.2).2.2.1.symm
  exact LiftBall.join (LiftBall.mono (h.lift_vertical B e w) hv)
    (LiftBall.mono (LiftBall.symm (h.lift_horizontal e w)) hs) B.step_pos B.r_pos

theorem lifted_nhds (o e : Plane A U x) :
    ∃ R : ℝ, 0 < R ∧ LiftBall (h.project x) o R ∈ 𝓝 e := by
  obtain ⟨R,hR,he⟩ := h.lifted_path B o e
  have ha := add_pos B.step_pos B.r_pos
  refine ⟨R + (B.stepSize + B.r),add_pos hR ha,?_⟩
  filter_upwards [h.lifted_local B e] with w hw
  exact LiftBall.join he hw hR ha

end Continuation
end OneSided.ProductCover
