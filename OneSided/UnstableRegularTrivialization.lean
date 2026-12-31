module

public import OneSided.UnstableRegularLocal
public import OneSided.UnstableRegularParam
public import OneSided.UnstableRestriction

/-!
# The C¹ unstable subbundle in the tangent bundle

These statements concern the actual tangent bundle, allowing any
compatible base distance. The trivialization straightens the entire
unstable subbundle. A second statement gives a fiber parameter and a
left inverse, both jointly C¹, normalized at the prescribed center.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tangent bundle trivialization of class C¹ in which the given
subspaces are constant under the identification of the fibers. -/
def HasTrivialization (U : ∀ x : M, Submodule ℝ (TangentSpace I x)) (p : M) : Prop :=
  ∃ e : Trivialization W (TotalSpace.proj : TangentBundle I M → M),
    p ∈ e.baseSet ∧ e.IsLinear ℝ ∧
    ContMDiffOn (I.prod 𝓘(ℝ,W)) (I.prod 𝓘(ℝ,W)) 1 e e.source ∧
    ContMDiffOn (I.prod 𝓘(ℝ,W)) (I.prod 𝓘(ℝ,W)) 1 e.toOpenPartialHomeomorph.symm e.target ∧
    ∀ x ∈ e.baseSet, ∀ v : TangentSpace I x,
      v ∈ U x ↔ ∃ w : U p, (e ⟨x,v⟩).2 = (e ⟨p,w⟩).2

theorem Straightening.trivialization {U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {p : M} (L : Straightening U p) : HasTrivialization U p := by
  refine ⟨L.chart,L.mem,inferInstance,L.project_smooth,L.include_smooth,fun x hx v => ?_⟩
  rw [← L.chart_straight hx v]
  constructor
  · intro h
    let w : U p := ⟨BundleHolder.write I p p (L.chart ⟨x,v⟩).2,h⟩
    refine ⟨w,?_⟩
    change _ = L.A p (BundleHolder.read I p p
      (BundleHolder.write I p p (L.chart ⟨x,v⟩).2))
    rw [L.center,BundleHolder.read_write (BundleHolder.mem_domain I p)]
  · rintro ⟨w,hw⟩
    rw [hw,L.chart_straight (y := p) L.mem]
    exact w.property

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- A family of fiberwise linear isomorphisms from the fixed fiber
at p, smooth in the base and fiber variable together. The inverse
coordinates extend to a C¹ map on the whole tangent bundle over O. -/
def HasFrame (U : ∀ x : M, Submodule ℝ (TangentSpace I x)) (p : M) : Prop :=
  ∃ (O : Set M) (s : ∀ x : M, U p →L[ℝ] TangentSpace I x)
      (r : ∀ x : M, TangentSpace I x →L[ℝ] U p),
    IsOpen O ∧ p ∈ O ∧ (∀ v : U p, s p v = (v : TangentSpace I p)) ∧
    ContMDiffOn (I.prod 𝓘(ℝ,U p)) (I.prod 𝓘(ℝ,W)) 1
      (fun z : M × U p => (⟨z.1,s z.1 z.2⟩ : TangentBundle I M)) (O ×ˢ univ) ∧
    ContMDiffOn (I.prod 𝓘(ℝ,W)) 𝓘(ℝ,U p) 1
      (fun z : TangentBundle I M => r z.proj z.snd) (TotalSpace.proj ⁻¹' O) ∧
    ∀ x ∈ O, (∃ e : U p ≃L[ℝ] U x, ∀ v : U p, s x v = (e v : TangentSpace I x)) ∧
      (∀ v, r x (s x v) = v) ∧ (∀ v, s x (r x v) = v ↔ v ∈ U x)

theorem Straightening.frame [FiniteDimensional ℝ W]
    {U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {p : M} (L : Straightening U p)
    {S : Submodule ℝ (TangentSpace I p)} (h : IsCompl S (U p)) : HasFrame U p :=
  ⟨L.O,L.param,L.component h,L.isOpen,L.mem,L.param_center,L.param_smooth,L.component_smooth h,
    fun x hx => ⟨L.param_isEquiv x hx,L.component_left h hx,L.component_right h hx⟩⟩

end OneSided.UnstableRegular

namespace OneSided.AnosovSplitting
open UnstableRegular
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

theorem unstable_trivialization (p : M) : HasTrivialization U p :=
  (A.unstable_straightening hf hi rate p).some.trivialization

theorem unstable_local_frame (p : M) : HasFrame U p :=
  (A.unstable_straightening hf hi rate p).some.frame (A.split p)

omit rate in
theorem stable_local_frame
    (hu : A.unstableEquation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) (p : M) : HasFrame S p := by
  have h := (A.unstableEquation11_iff _ _ (hf.of_le one_le_two) (hi.of_le one_le_two)).mp hu
  exact (A.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)))
    |>.unstable_local_frame hi hf h p

end OneSided.AnosovSplitting
