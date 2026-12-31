module

public import OneSided.UnstableRegularLeaves
public import OneSided.UnstableRegular
public import OneSided.BundleHolderAlphaAdapted
public import OneSided.LocalAdditionHolder

/-!
# The local regularity lemma for the original Anosov diffeomorphism

The bundle assertion requires C². The regularity of the unstable
holonomies on stable plaques already follows with locally Hölder
derivative. Local coordinates are constructed with the stable tangent
space at a prescribed base point as their Euclidean model.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.AnosovSplitting

open UnstableRegular BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [ConnectedSpace M] [Nontrivial M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    (A : AnosovSplitting I f S U)

include A

theorem regular_holonomies (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    (rate : stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi)
    (p : M) : RegularLeaves f (S p) := by
  obtain ⟨frames,adapt⟩ := A.holder_and_adapted_alpha hf hi p
  obtain ⟨L,hL⟩ := LocalAddition.exists_log (M := M) (I := I)
  obtain ⟨T,_,_,_Q,h,ha⟩ := LocalAddition.exists_family hL adapt
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) hL.smoothLog
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := h.centered.realize h.smooth h.joint h.common A (h.adapted ha)
    hp (h.regularRow_holder hf)
  obtain ⟨n,hn,B,_,⟨g⟩,hc,hm⟩ :=
    ((eventually_gt_atTop 0).and
      (A.charts hf.c1 (hf.inverse hi).c1 ha' hs hj' G)).exists
  have m := B.horizontal_of_tangent I (fun x => (hc.center x).contMDiffAt) hm
  exact GoodPower.original hn (good_power g m (hc.strict (hf.c1.iterate n))
    ((g.rate_iff m hc.dimension _ _ (fun x => (hc.center x).mdifferentiableAt one_ne_zero)).mp
      (rate.power hf.c1 hn)))

/-- The two conclusions of the local regularity lemma in §2. The first
uses ordinary fixed tangent coordinates. The second gives one family
of normalized leaf charts, with a uniform differential and inverse
differential bound of two and absolute Jacobian tending to one. -/
theorem local_regularity (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) (p : M) :
    (∃ F : W → (W →L[ℝ] W), ContDiffAt ℝ 1 F (extChartAt I p p) ∧
      ∀ᶠ y in 𝓝 p,
        let P := F (extChartAt I p y)
        P*P = P ∧ (∀ v, P v = v ↔ write I p y v ∈ U y) ∧
          (∀ v, P v = 0 ↔ write I p p v ∈ S p)) ∧
    RegularLeaves f (S p) :=
  ⟨A.unstable_contDiff hf hi rate p,
    A.regular_holonomies (COneHolder.of_two hf) (hi.mdifferentiable (by norm_num)) rate p⟩

end OneSided.AnosovSplitting
