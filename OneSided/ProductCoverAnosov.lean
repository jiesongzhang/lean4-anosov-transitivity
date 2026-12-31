module

public import OneSided.ProductCoverGraphs
public import OneSided.PointwiseCriterion

/-!
# From the Riemannian one-sided rate to the product covering

The hypotheses here are the same local frame and differentiability
hypotheses as for the one-sided mixing theorem in this project. They
allow general models with corners. The rate and the two asymptotic
classes are for the original dynamics.
-/

@[expose] public section

open Manifold Function Filter Metric Set Topology Bundle
namespace OneSided

namespace ProductCover

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] [MetricSpace M]

/-- Even at a boundary point, the intersection with the range
of the model in a small ball is convex. -/
theorem basis_of_model (I : ModelWithCorners ℝ W H) [ChartedSpace H M] :
    SimplyConnectedBasis M := by
  intro q r hr
  let e := chartAt H q
  have hq : q ∈ e.source := mem_chart_source H q
  have hq' : e q ∈ e.symm.source := e.map_source hq
  have hn : e.symm ⁻¹' ball q r ∈ 𝓝 (e q) := (e.symm.continuousAt hq')
    (by rw [e.left_inv hq]; exact ball_mem_nhds _ hr)
  let U := e.symm.source ∩ e.symm ⁻¹' ball q r
  have hu : U ∈ 𝓝 (e q) := inter_mem (e.symm.open_source.mem_nhds hq') hn
  have hv : I.symm ⁻¹' U ∈ 𝓝 (I (e q)) :=
    I.continuous_symm.continuousAt (by rwa [I.left_inv])
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hv
  let V := I ⁻¹' ball (I (e q)) δ
  have hm : e q ∈ V := mem_ball_self hδ
  have hV : V ⊆ U := by
    intro z hz
    have hh : I.symm (I z) ∈ U := hsub hz
    rwa [I.left_inv] at hh
  refine ⟨e.symm '' V,e.symm.isOpen_image_of_subset_source (isOpen_ball.preimage I.continuous)
    (hV.trans inter_subset_left),⟨_,hm,e.left_inv hq⟩,
    image_subset_iff.mpr (hV.trans inter_subset_right),?_⟩
  have hcon : Convex ℝ (I '' V) := by
    unfold V
    rw [image_preimage_eq_inter_range]
    exact (convex_ball _ _).inter I.convex_range
  let _ := hcon.contractibleSpace ⟨_,mem_image_of_mem I hm⟩
  have hs : IsSimplyConnected V := I.isClosedEmbedding.isEmbedding.isSimplyConnected_image.mp
    (inferInstance : SimplyConnectedSpace (I '' V))
  let φ := e.symm.homeomorphOfImageSubsetSource (hV.trans inter_subset_left) rfl
  exact φ.toHomotopyEquiv.simplyConnectedSpace_iff.mp hs

variable [CompactSpace M] {f : M ≃ₜ M}

/-- Each coordinate slice maps onto the corresponding asymptotic
class for f itself. The intrinsic slice identifications are the
homeomorphisms horizontal and upright. -/
theorem original_slices (L : AtlasPower f) (h : Continuation L.pair.forward L.pair.backward)
    {x : M} (e : Plane L.pair.forward L.pair.backward x) :
    range (fun z => h.project x (z,e.2)) = Dynamics.stableSet f e.2.pt ∧
    range (fun v => h.project x (e.1,v)) = Dynamics.stableSet f.symm e.1.pt := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small L.pair.forward L.pair.backward
    L.pair.fixed.shadowing zero_lt_one
  constructor
  · ext z
    rw [mem_stableSet_iff_asymptotic,← asymptotic_power_iff f L.positive]
    constructor
    · rintro ⟨w,rfl⟩
      exact (h.horizontal e.2 w).stable
    · intro hz
      let w : OrbitLeaf L.pair.forward e.2.pt := ⟨z,hz⟩
      exact ⟨(h.horizontal e.2).symm w,congrArg OrbitLeaf.pt ((h.horizontal e.2).apply_symm_apply w)⟩
  · ext v
    rw [mem_stableSet_iff_asymptotic,← asymptotic_power_iff f.symm L.positive]
    constructor
    · rintro ⟨w,rfl⟩
      exact (h.upright B e.1 w).stable
    · intro hv
      let w : OrbitLeaf L.pair.backward e.1.pt := ⟨v,hv⟩
      exact ⟨(h.upright B e.1).symm w,congrArg OrbitLeaf.pt ((h.upright B e.1).apply_symm_apply w)⟩

end ProductCover

open ProductCover

namespace BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)
    (hc : B.LocalCoordinates I) (hm : B.HorizontalNorm I)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include G hc hm hf

theorem quantitative_of_riemannian
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : HasQuantitativePower f := by
  have m := B.horizontal_of_tangent I (fun x => (hc.center x).contMDiffAt) hm
  exact G.quantitativePower m (hc.strict hf)
    ((G.rate_iff m hc.dimension _ _ (fun x => (hc.center x).mdifferentiableAt one_ne_zero)).mp rate)

end BlockCharts

namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem quantitativePower
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : HasQuantitativePower f := by
  obtain ⟨n,hn,B,_,⟨g⟩,hc,hm⟩ :=
    ((eventually_gt_atTop 0).and (A.charts hf hi adapt smooth param G)).exists
  exact HasQuantitativePower.of_power hn
    (B.quantitative_of_riemannian g hc hm (hf.iterate n) (hi.iterate n) (rate.power hf hn))

end AnosovSplitting

namespace CenteredFamily

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi

theorem quantitativePower (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : HasQuantitativePower f := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.quantitativePower hf hi ha' hs hj' G rate

/-- Lemma 7.1, with the choice of the single power and the original-time
rate as in the mixing criterion. -/
theorem universalProduct (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ (L : AtlasPower f) (p : Continuation L.pair.forward L.pair.backward),
      ∀ x : M, Surjective (p.project x) ∧ IsCoveringMap (p.project x) ∧
        SimplyConnectedSpace (Plane L.pair.forward L.pair.backward x) ∧
        ∀ e : Plane L.pair.forward L.pair.backward x,
          range (fun z => p.project x (z,e.2)) = Dynamics.stableSet f e.2.pt ∧
          range (fun v => p.project x (e.1,v)) = Dynamics.stableSet f.symm e.1.pt := by
  obtain ⟨L,p,H,-⟩ := (C.quantitativePower h hj hl A ha hp hd hf hi rate).cover (basis_of_model I)
  exact ⟨L,p,fun x => ⟨(H x).1,(H x).2.1,(H x).2.2,original_slices L p⟩⟩

end CenteredFamily
end OneSided
