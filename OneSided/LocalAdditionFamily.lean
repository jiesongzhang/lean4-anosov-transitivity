module

public import OneSided.LocalAdditionStep
public import OneSided.LocalAdditionCompact
public import OneSided.LocalAdditionSmoothLog

/-!
# Selecting a compact family of adapted moving charts

The local inverse theorem is applied separately on each member of a
finite cover. The inverse, reference chart and local frame function
are fixed on each piece.
-/

@[expose] public section
noncomputable section
open Bundle
open Manifold Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

structure Family (M W Z T : Type) [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  projBase : T → M
  proj : Continuous projBase
  onto : Surjective projBase
  d : T → Patch M W Z
  fixed : ∀ p : T, ∀ᶠ t in 𝓝 p, d t = d p

structure Family.Valid {W H M T Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Family M W Z T) (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) : Prop where
  regular : Regular I L
  good : ∀ p, (A.d p).Good I L (A.projBase p)

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ∀ x : M, M → TangentSpace I x}
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

structure Patch.Aligned (D : Patch M W (E × V)) (I : ModelWithCorners ℝ W H)
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) : Prop where
  horizontal : ∀ z, D.basis I x z ∈ S x ↔ z.2 = 0
  vertical : ∀ z, D.basis I x z ∈ U x ↔ z.1 = 0
  normS : ∀ u, ‖D.basis I x (u,0)‖ = ‖u‖
  normU : ∀ v, ‖D.basis I x (0,v)‖ = ‖v‖

omit [I.Boundaryless] in
theorem exists_patch [FiniteDimensional ℝ W] (hL : Regular I L)
    (hQ : AnosovSplitting.LocalAdaptedFrames S U E V) (a : M) :
    ∃ D : Patch M W (E × V), ∀ᶠ y in 𝓝 a, D.Good I L y ∧ D.Aligned I S U y := by
  obtain ⟨Q,hQ'⟩ := hQ a
  have ha : a ∈ (extChartAt I a).source := mem_extChartAt_source _
  have hz : ∀ᶠ v in 𝓝 (extChartAt I a a), expression I L a (v,v) = 0 :=
    Eventually.of_forall fun v => by simp only [expression,hL.zero,map_zero]
  obtain ⟨P,hP⟩ := inverse_family hz (hL.smooth _ _ ha) (hL.derivative _ _ ha)
  refine ⟨⟨a,P,Q⟩,?_⟩
  filter_upwards [(isOpen_extChartAt_source (I := I) a).eventually_mem ha,hQ',
    (chart_smooth ha).continuousAt.eventually hP] with y hy hq hp
  exact ⟨⟨hy,hp,hq.1⟩,hq.2.1,hq.2.2.1,hq.2.2.2.1,hq.2.2.2.2⟩

omit [I.Boundaryless] in
theorem exists_family [CompactSpace M] [FiniteDimensional ℝ W] (hL : Regular I L)
    (hQ : AnosovSplitting.LocalAdaptedFrames S U E V) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T)
      (A : Family M W (E × V) T), A.Valid I L ∧
        ∀ p, (A.d p).Aligned I S U (A.projBase p) := by
  obtain ⟨T,_,_,projBase,d,hp,ho,hf,h⟩ := compact_choice
    (fun y (D : Patch M W (E × V)) => D.Good I L y ∧ D.Aligned I S U y)
    (exists_patch hL hQ)
  exact ⟨T,inferInstance,inferInstance,⟨projBase,hp,ho,d,hf⟩,
    ⟨hL,fun p => (h p).1⟩,fun p => (h p).2⟩

end OneSided.LocalAddition
