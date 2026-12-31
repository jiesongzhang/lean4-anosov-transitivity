module

public import OneSided.BorelPoint
public import OneSided.GraphTransition

/-!
# Leaf frame data from the ambient charts

Only horizontal metric normalization, strict differentiability of the
horizontal transitions at zero and measurability of individual chart
evaluations are used. Neither a stable graph derivative nor a measurable
family of chosen local inverses is required.
-/

@[expose] public section
open Set Metric Filter Topology Function
open scoped NNReal
namespace OneSided.BlockCharts.StableModel

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  {g : M ≃ₜ M} {B : BlockCharts g E V} (P : B.StableModel)

omit [FiniteDimensional ℝ V] [BorelSpace E] [BorelSpace M] in
theorem frameData_of_point (h : B.UniformHorizontalMetric)
    (hd : B.StrictTransitions) (hb : ∃ r > (0 : ℝ), ∃ G : M × E → M, Measurable G ∧
      ∀ x s, s ∈ ball 0 r → G (x,s) = P.point x s) : Nonempty P.FrameData := by
  classical
  obtain ⟨r,hr,hm⟩ := P.uniform_graph_metric h (show 1 < (33/32 : ℝ) by norm_num)
  obtain ⟨d,hd',ht⟩ := P.graph_transition hd
  obtain ⟨δ,hδ,G,hG,hg⟩ := hb
  let R := min r (min d δ)
  have sub : ball (0 : E) R ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have ex (x : M) (s : E) : ∃ T : E ≃L[ℝ] E, s ∈ ball 0 R →
      HasStrictFDerivAt (fun u => (P.coord (P.point x s) (P.point x u)).1)
        T.toContinuousLinearMap s := by
    by_cases hs : s ∈ ball 0 R
    · obtain ⟨T,hT⟩ := ht x s
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs)
      exact ⟨T,fun _ => hT⟩
    exact ⟨ContinuousLinearEquiv.refl ℝ E,fun hs' => (hs hs').elim⟩
  choose T hT using ex
  refine ⟨R,lt_min hr (lt_min hd' hδ),fun x => ?_,
    fun x s hs u hu => (hm x s (sub hs) u (sub hu)).2,T,hT,
    G,hG,fun x s hs => hg x s (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hs)⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs u hu
  rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat]
  exact (hm x s (sub hs) u (sub hu)).1

theorem nonempty_frameData (h : B.UniformHorizontalMetric)
    (hd : B.StrictTransitions) (hb : B.BorelGerm) : Nonempty P.FrameData :=
  P.frameData_of_point h hd (P.borel_point hb)

/-- The input to the intrinsic frame and tangent chart constructors,
obtained from properties of the original ambient charts only. -/
noncomputable def frameData (h : B.UniformHorizontalMetric)
    (hd : B.StrictTransitions) (hb : B.BorelGerm) : P.FrameData :=
  (P.nonempty_frameData h hd hb).some

end OneSided.BlockCharts.StableModel
