module

public import OneSided.ClosedAnosov
public import OneSided.PathTransport

/-!
# The transport and polynomial estimates on the same universal cover

Use the given Riemannian distance for the length statement. The two leaf
atlases use a positive iterate. Their points are exactly the asymptotic
classes of the original map, and their intrinsic distances are infima of
ambient variations of paths in these leaves.
-/

@[expose] public section
open Manifold Bundle Function Set Metric
open OneSided.ProductCover
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

theorem quantitative_geometry : HasQuantitativePower f := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ :=
    A.localCharts hf hi
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  exact C.quantitativePower h hj hl A ha hp hd (hf.of_le one_le_two) (hi.of_le one_le_two) rate

/-- Uniform transport along arbitrary rectifiable paths, and the two
polynomial leg bounds on the corresponding simply connected cover. -/
theorem transport_and_product :
    ∃ (L : AtlasPower f) (r : ℝ) (p : Continuation L.pair.forward L.pair.backward),
      0 < r ∧ Quantitative L.pair.forward L.pair.backward r ∧
      (∀ x : M, Surjective (p.project x) ∧ IsCoveringMap (p.project x) ∧
        SimplyConnectedSpace (Plane L.pair.forward L.pair.backward x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ {x : M}
        (β : unitInterval → OrbitLeaf L.pair.backward x), Continuous β →
        β 0 = OrbitLeaf.center L.pair.backward x →
        BoundedVariationOn (OrbitLeaf.pt ∘ β) univ →
        Continuous (fun v : unitInterval × OrbitLeaf L.pair.forward x ↦
          (p.horizontal (β v.1) v.2).pt) ∧
        (∀ z, (p.horizontal (β 0) z).pt = z.pt) ∧
        (∀ t, (p.horizontal (β t) (OrbitLeaf.center L.pair.forward x)).pt = (β t).pt) ∧
        (∀ z : OrbitLeaf L.pair.forward x, ∃ γ : unitInterval → OrbitLeaf L.pair.backward z.pt,
          Continuous γ ∧ ∀ t, (γ t).pt = (p.horizontal (β t) z).pt) ∧
        ∀ t, ∀ z ∈ closedBall (OrbitLeaf.center L.pair.forward x) r,
          dist (p.horizontal (β t) z) (OrbitLeaf.center L.pair.forward (β t).pt) ≤
            K * (1 + (eVariationOn (OrbitLeaf.pt ∘ β) univ).toReal) ^ ε) ∧
      ∃ C q : ℝ, 0 < C ∧ 0 < q ∧
        ∀ {x : M} (e w : Total p L.pair.fixed.shadowing x),
          dist e w ≤ e.du (e.meet w) + w.ds (e.meet w) ∧
          e.du (e.meet w) + w.ds (e.meet w) ≤ C * (1 + dist e w) ^ q := by
  obtain ⟨L,r,hr,Q⟩ := A.quantitative_geometry hf hi rate
  let p := Q.continuation hr
  have hs := L.pair.fixed.shadowing
  obtain ⟨B,-⟩ := LocalRectangle.exists_small L.pair.forward L.pair.backward hs zero_lt_one
  refine ⟨L,r,p,hr,Q,?_,?_,Total.polynomial p hs hr Q⟩
  · intro x
    obtain ⟨ho,hc⟩ := p.covering hs x
    exact ⟨ho,hc,planeSimplyConnected (basis_of_model I) B x⟩
  · intro ε he
    obtain ⟨K,hK,H⟩ := p.path_estimate Q he
    refine ⟨K,hK,?_⟩
    intro x β hβ h0 hfin
    obtain ⟨hc,hs',ht,hu⟩ := p.path_transport B β hβ h0
    exact ⟨hc,hs',ht,hu,H β hβ h0 hfin⟩

end OneSided.AnosovSplitting
