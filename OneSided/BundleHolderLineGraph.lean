module

public import OneSided.BlockDifferential
public import OneSided.SpectrumBridgeDimension

/-!
# A dimension bound from a local stable graph

Consider a continuous parametrization that is injective near zero.
Suppose all forward iterates remain uniformly close to the central
orbit when the parameter is small. The graph theorem identifies these
points with horizontal coordinates. The graph metric estimate ensures
that these coordinates depend continuously on the parameter, so their
dimension bounds the dimension of the parameter space.
-/

@[expose] public section
open Filter Function Metric Topology Set Module
namespace OneSided.TorusLine

variable {M E V Z : Type} [MetricSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : M ≃ₜ M} {B : BlockCharts g E V}

theorem graph_dimension (P : B.StableModel) (hm : B.HorizontalMetric)
    (p : Z → M) (hp : Continuous p) (hi : ∃ s ∈ 𝓝 0, InjOn p s)
    (ho : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : Z in 𝓝 0, ∀ i : ℕ,
      dist (g^[i] (p 0)) (g^[i] (p z)) < ε) :
    finrank ℝ Z ≤ finrank ℝ E := by
  let x := p 0
  let F (z : Z) := (P.coord x (p z)).1
  have hF : Tendsto F (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto (0 : E × V)).comp ((P.coord_tendsto x).comp (hp.tendsto 0))
  have he : ∀ᶠ z in 𝓝 0, B.φ x (P.graph x (F z)) = p z := by
    filter_upwards [ho _ P.radius] with z hz
    change ∀ i : ℕ, dist (g^[i] x) (g^[i] (p z)) < P.ρ at hz
    rw [BlockCharts.StableModel.graph,show F z = (P.coord x (p z)).1 from rfl,
      P.identify x (p z) hz 0]
    exact (P.lift x (p z) (hz 0)).1
  obtain ⟨s,hs,his⟩ := hi
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (P.graph_metric hm x one_lt_two)
  let U := {z | z ∈ s ∧ B.φ x (P.graph x (F z)) = p z ∧ F z ∈ ball 0 r}
  have hU : U ∈ 𝓝 0 := inter_mem hs (inter_mem he (hF (ball_mem_nhds 0 hr)))
  apply SpectrumBridge.finrank_le_of_injOn hU (f := F)
  · intro z hz
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hp'⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := z)) _
      (half_pos hε)
    refine ⟨δ,hδ,fun {w} hw hwz => ?_⟩
    have hb := (h (y := (F w,F z)) (max_lt (mem_ball.mp hw.2.2) (mem_ball.mp hz.2.2))).2
    change dist (F w) (F z) ≤ 2 * dist (B.φ x (P.graph x (F w))) (B.φ x (P.graph x (F z))) at hb
    rw [hw.2.1,hz.2.1] at hb
    linarith [hp' hwz]
  · intro z hz w hw eq
    apply his hz.1 hw.1
    rw [← hz.2.1,← hw.2.1,eq]

end OneSided.TorusLine
