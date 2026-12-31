module

public import OneSided.StableTangent
public import OneSided.LeafDifferential

/-!
# Realizing the stable derivative on the intrinsic atlas

The metric condition concerns only horizontal slices of the given
ambient charts, at a common small vertical coordinate. The derivative
of the actual stable graph at its center is horizontal. Comparing a
graph chord to the horizontal chord with the same projections therefore
gives first-order normalization on the leaf. No stable leaf chart is
postulated.
-/

@[expose] public section

open Function Filter Metric Set Topology
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M} (B : BlockCharts g S U)

/-- Ambient first-order normalization along the horizontal slices.
The vertical coordinate is shared by both endpoints of each chord.
There is no metric normalization assumption on the vertical direction. -/
def HorizontalMetric : Prop :=
  ∀ x : M, ∀ t : ℝ, 1 < t → ∀ᶠ w : S × S × U in 𝓝 (0,0,0),
    dist (B.φ x (w.1,w.2.2)) (B.φ x (w.2.1,w.2.2)) ≤ t * dist w.1 w.2.1 ∧
    dist w.1 w.2.1 ≤ t * dist (B.φ x (w.1,w.2.2)) (B.φ x (w.2.1,w.2.2))

private theorem metric_slack {s t A : ℝ} (hs : 1 < s) (hst : s < t) (ha : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ A * ε ≤ t-s ∧ s * t * (A * ε) ≤ t-s := by
  have hd := sub_pos.mpr hst
  have hu : 1 < s*t := hs.trans (lt_mul_of_one_lt_right (zero_lt_one.trans hs) (hs.trans hst))
  have hp := zero_lt_one.trans hu
  refine ⟨((t-s)/(s*t))/A, div_pos (div_pos hd hp) ha, ?_⟩
  rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hp.ne']
  exact ⟨div_le_self hd.le hu.le,le_rfl⟩

private theorem metric_compare {s t A ε b : ℝ} {u v w : M} (hs : 1 < s) (ht : s < t)
    (h₁ : A * ε ≤ t-s) (h₂ : s * t * (A * ε) ≤ t-s) (hb : 0 ≤ b)
    (hw : dist u v ≤ s * b) (hv : b ≤ s * dist u v)
    (he : dist v w ≤ A * ε * b) : dist u w ≤ t * b ∧ b ≤ t * dist u w := by
  have hs₀ := zero_lt_one.trans hs
  have ht₀ := hs₀.trans ht
  constructor
  · linarith only [dist_triangle u v w, hw, he, mul_le_mul_of_nonneg_right h₁ hb]
  · have h := hv.trans (mul_le_mul_of_nonneg_left ((dist_triangle_right u v w).trans
      (add_le_add le_rfl he)) hs₀.le)
    apply le_of_mul_le_mul_left _ hs₀
    linarith only [mul_le_mul_of_nonneg_left h ht₀.le,mul_le_mul_of_nonneg_right h₂ hb]

namespace StableModel

variable {B} (P : B.StableModel)

/-- Transfer the horizontal metric comparison to actual graph chords. -/
theorem graph_metric (hmetric : B.HorizontalMetric) (x : M) {t : ℝ} (ht : 1 < t) :
    ∀ᶠ w : S × S in 𝓝 (0,0),
      dist (B.φ x (P.graph x w.1)) (B.φ x (P.graph x w.2)) ≤ t * dist w.1 w.2 ∧
      dist w.1 w.2 ≤ t * dist (B.φ x (P.graph x w.1)) (B.φ x (P.graph x w.2)) := by
  obtain ⟨s,hs,hst⟩ := exists_between ht
  obtain ⟨ε,hε,h₁,h₂⟩ := metric_slack hs hst B.posA
  have hg : Tendsto (P.graph x) (𝓝 0) (𝓝 0) := P.traj_tendsto x 0
  have hg₁ : Tendsto (fun w : S × S => (P.graph x w.1).2) (𝓝 (0,0)) (𝓝 0) :=
    (continuous_snd.tendsto (0 : S × U)).comp (hg.comp (continuous_fst.tendsto (0,0)))
  have hhor : Tendsto (fun w : S × S => (w.1,w.2,(P.graph x w.1).2))
      (𝓝 (0,0)) (𝓝 (0,0,0)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds hg₁)
  have hv : Tendsto (fun w : S × S => (x,g x,(w.2,(P.graph x w.1).2),P.graph x w.2))
      (𝓝 (0,0)) (𝓝 (x,g x,0,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (((continuous_snd.tendsto _).prodMk_nhds hg₁).prodMk_nhds
        (hg.comp (continuous_snd.tendsto _))))
  have he : ∀ᶠ y in 𝓝 (0 : S), (P.graph x y).1 = y := by
    filter_upwards [closedBall_mem_nhds (0 : S) P.pos] with y hy
    exact P.horizontal _ _ (by simpa only [mem_closedBall,dist_zero_right] using hy)
  filter_upwards [hhor.eventually (hmetric x s hs), hv.eventually (B.germ x),
    P.vertical_small x hε,prod_mem_nhds he he] with w hw hw' hb hf
  have e₁ : (P.graph x w.1).1 = w.1 := hf.1
  have e₂ : (P.graph x w.2).1 = w.2 := hf.2
  have ez : P.graph x w.1 = (w.1,(P.graph x w.1).2) := Prod.ext e₁ rfl
  have bd : dist (w.2,(P.graph x w.1).2) (P.graph x w.2) ≤ ε * dist w.1 w.2 := by
    rw [Prod.dist_eq,e₂,dist_self,max_eq_right dist_nonneg]
    exact hb
  rw [ez]
  apply metric_compare hs hst h₁ h₂ dist_nonneg hw.1 hw.2
  rw [mul_assoc]
  exact hw'.2.2.1.trans (mul_le_mul_of_nonneg_left bd B.posA.le)

variable [CompactSpace M] {N : ℕ} {A : PathAtlas (power g N)} {x : M}

theorem stable_coord (z : OrbitLeaf A x) :
    Tendsto (fun w : OrbitLeaf A x => (P.coord z.pt w.pt).1) (𝓝 z) (𝓝 0) :=
  (continuous_fst.tendsto (0 : S × U)).comp
    ((P.coord_tendsto z.pt).comp (OrbitLeaf.continuous_pt.tendsto z))

theorem graph_image (hN : 0 < N) (z : OrbitLeaf A x) :
    ∀ᶠ w in 𝓝 z, B.φ z.pt (P.graph z.pt (P.coord z.pt w.pt).1) = w.pt := by
  filter_upwards [P.near hN z] with w hw
  rw [graph,P.identify _ _ hw 0]
  exact (P.lift _ _ (hw 0)).1

theorem normalize (hmetric : B.HorizontalMetric) (hN : 0 < N) (z : OrbitLeaf A x)
    (t : ℝ) (ht : 1 < t) :
    ∀ᶠ w : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      dist w.1.pt w.2.pt ≤ t * dist (P.coord z.pt w.1.pt).1 (P.coord z.pt w.2.pt).1 ∧
      dist (P.coord z.pt w.1.pt).1 (P.coord z.pt w.2.pt).1 ≤ t * dist w.1.pt w.2.pt := by
  have hs := (P.stable_coord z).prodMap_nhds (P.stable_coord z)
  have hi := P.graph_image hN z
  filter_upwards [hs.eventually (P.graph_metric hmetric z.pt ht),prod_mem_nhds hi hi] with w h hw
  rcases w with ⟨p,q⟩
  have hp : B.φ z.pt (P.graph z.pt (P.coord z.pt p.pt).1) = p.pt := hw.1
  have hq : B.φ z.pt (P.graph z.pt (P.coord z.pt q.pt).1) = q.pt := hw.2
  simpa only [Prod.map_apply,hp,hq] using h

/-- The restriction in these graph coordinates really acts on the
ambient points of the leaf by the chosen iterate. -/
theorem step (hN : 0 < N) (z : OrbitLeaf A x) :
    ∃ φ : S → S,
      HasStrictFDerivAt φ (segment g B.stable N z.pt).toContinuousLinearMap
        (P.coord z.pt z.pt).1 ∧
      ∀ᶠ w in 𝓝 z, φ (P.coord z.pt w.pt).1 =
        (P.coord (power g N z.pt) (power g N w.pt)).1 := by
  refine ⟨fun s => (B.travelMap z.pt N (P.graph z.pt s)).1,?_,?_⟩
  · rw [P.coord_center]
    exact P.strict_restriction _ _
  filter_upwards [P.near hN z,(P.stable_coord z).eventually (P.travel_graph z.pt N)]
    with w hw he
  rw [he, P.identify _ _ hw]
  rfl

end StableModel

variable [CompactSpace M] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

/-- One horizontal normalization hypothesis and the original block charts
supply the differential for every intrinsic atlas of every positive power. -/
noncomputable def leafDifferential (hmetric : B.HorizontalMetric)
    {N : ℕ} (hN : 0 < N) (A : PathAtlas (power g N)) (J : M → M → S ≃ₗᵢ[ℝ] S)
    (hJ : FiberCocycle.ContinuousInFrames (V := fun _ => S) (g := ⇑g) B.stable J) :
    LeafDifferential A (B.cocycle J hJ) where
  coord x y := (B.stable_model.some.coord x y).1
  normalized _ z := B.stable_model.some.normalize hmetric hN z
  step _ z := by
    rw [Cocycle.block,Nat.mul_one]
    exact B.stable_model.some.step hN z

end OneSided.BlockCharts
