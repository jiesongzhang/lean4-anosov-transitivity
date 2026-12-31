module

public import OneSided.UnstableRegularImmersion
public import OneSided.UnstableRegularAllPoints
public import OneSided.UnstableRegularLemma

/-!
# The local regularity lemma with all derivatives realized in the ambient manifold

The C¹ stable plaques in this statement are parametrizations of the actual
stable leaves. Each plaque is an immersion at every source point, its
differential identifies the model with the prescribed stable tangent space
and the centered differential is an isometry. Thus the absolute Jacobians
in the holonomy conclusion are measured for the Riemannian tangent norms.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]

def ImmersedLeaves (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] (f : M ≃ₜ M)
    (S : ∀ x : M, Submodule ℝ (TangentSpace I x)) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  let _ : MeasurableSpace E := borel E
  ∃ (n : ℕ) (_ : 0 < n) (L : AtlasPower (power f n)) (C : Cocycle (⇑(power f n)) E)
    (D : LeafDifferential L.pair.forward C) (K : TangentAtlas D)
    (B : LocalRectangle L.pair.forward L.pair.backward),
    (∀ x, range (fun z : OrbitLeaf L.pair.forward x => z.pt) = Dynamics.stableSet f x) ∧
    (∀ x, range (fun z : OrbitLeaf L.pair.backward x => z.pt) = Dynamics.stableSet f.symm x) ∧
    Immersed I S K ∧
    (∀ x (z : OrbitLeaf L.pair.forward x) (t : E), t ∈ (K.chart x z).source →
      ∃ e : E ≃L[ℝ] S (plaque K z t), ∀ v : E,
        mfderiv 𝓘(ℝ,E) I (plaque K z) t v = (e v : TangentSpace I (plaque K z t))) ∧
    RegularBrackets K B ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ B.ε ∧
      ∀ x y (z : OrbitLeaf L.pair.forward x), dist y z.pt < δ → RegularGerm (hol K B y z) ε

end OneSided.UnstableRegular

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

theorem immersed_holonomies (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    (rate : stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi)
    (p : M) : ImmersedLeaves I f S (S p) := by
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
  let _ : MeasurableSpace (S p) := borel (S p)
  obtain ⟨R,C,D,K,B',hr,himm⟩ :=
    immersed_power g m hc (hf.c1.iterate n)
      ((g.rate_iff m hc.dimension _ _ (fun x => (hc.center x).mdifferentiableAt one_ne_zero)).mp
        (rate.power hf.c1 hn))
  rw [stableSpace.power_eq hf.c1 hn,← (show S = stableSpace I f from funext A.stable_eq)] at himm
  exact ⟨n,hn,R,C,D,K,B',leaf_range f hn R.positive _,
    leaf_range f.symm hn R.positive _,himm,
    (fun _ z _ ht => himm.derivative z ht),hr,fun _ => hr.ambient K⟩

end OneSided.AnosovSplitting
