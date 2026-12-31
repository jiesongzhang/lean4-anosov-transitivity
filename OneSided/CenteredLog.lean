module

public import OneSided.BallLifting
public import OneSided.ProjectedLog

/-!
# Centered coordinates from a local addition

A common logarithm identifies nearby endpoints with vectors in the
tangent space of the center. Its inverse identity is required only as
a germ along the zero section. In particular no domain size, inverse
bound or transition between different centers is part of the data.
-/

@[expose] public section
open Manifold Filter Topology Function Metric Bundle Set

namespace OneSided.CenteredFamily

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}

noncomputable def frame (I : ModelWithCorners ℝ W H) (p : T) (z : E × V) :
    TangentSpace I (C.π p) :=
  tangentSpaceCast I (C.φ p 0) (C.π p) (mfderiv 𝓘(ℝ,E × V) I (C.φ p) 0 z)

def CommonLog (I : ModelWithCorners ℝ W H) (log : ∀ x : M, M → TangentSpace I x) : Prop :=
  ∀ p : T, ∀ᶠ y : T × E × V in 𝓝 (p,0),
    log (C.π y.1) (C.φ y.1 y.2) = C.frame I y.1 y.2

noncomputable def coord (I : ModelWithCorners ℝ W H) (log : ∀ x : M, M → TangentSpace I x)
    (p : T) (y : M) : E × V :=
  invFun (C.frame I p) (log (C.π p) y)

noncomputable def stepDerivative (I : ModelWithCorners ℝ W H)
    (log : ∀ x : M, M → TangentSpace I x) (f : M ≃ₜ M) (p q : T) (z : E × V) :=
  fderiv ℝ (C.coord I log q ∘ f ∘ C.φ p) z

/-- Local estimates of the horizontal row, in the spatial variable
only. The two frames are related by an exact step of the dynamics. -/
def RegularRow (I : ModelWithCorners ℝ W H) (log : ∀ x : M, M → TangentSpace I x)
    (f : M ≃ₜ M) : Prop :=
  ∀ p q, f (C.π p) = C.π q → ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
    ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0), f (C.π t.1.1) = C.π t.1.2 →
      ‖(ContinuousLinearMap.fst ℝ E V).comp (C.stepDerivative I log f t.1.1 t.1.2 t.2) -
        (ContinuousLinearMap.fst ℝ E V).comp (C.stepDerivative I log f t.1.1 t.1.2 0)‖ ≤
          K * ‖t.2‖ ^ α

structure Adapted (I : ModelWithCorners ℝ W H) [RiemannianBundle (fun x : M => TangentSpace I x)]
    (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop where
  horizontal : ∀ p z, C.frame I p z ∈ S (C.π p) ↔ z.2 = 0
  vertical : ∀ p z, C.frame I p z ∈ U (C.π p) ↔ z.1 = 0
  normS : ∀ p u, ‖C.frame I p (u,0)‖ = ‖u‖
  normU : ∀ p v, ‖C.frame I p (0,v)‖ = ‖v‖

theorem bijective (h : C.Smooth I) (p : T) : Bijective (C.frame I p) :=
  ((h p).self_of_nhds.mfderivToContinuousLinearEquiv one_ne_zero).bijective

theorem coord_spec (h : C.Smooth I) (p : T) (x : M) :
    C.frame I p (C.coord I log p x) = log (C.π p) x :=
  invFun_eq ((C.bijective h p).surjective _)

theorem common_radius [CompactSpace T] (h : C.Smooth I) (hl : C.CommonLog I log) :
    ∃ r > (0 : ℝ), ∀ p z, ‖z‖ ≤ r →
      IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (C.φ p) z ∧ C.coord I log p (C.φ p z) = z := by
  let P (z : E × V) (p : T) := IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (C.φ p) z ∧
    C.coord I log p (C.φ p z) = z
  have hu : ∀ᶠ z in 𝓝 (0 : E × V), ∀ p ∈ (univ : Set T), P z p := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    have ht : Tendsto Prod.swap (𝓝 ((0 : E × V),p)) (𝓝 (p,0)) :=
      continuous_swap.tendsto _
    filter_upwards [ht.eventually (h p),ht.eventually (hl p)] with y hy he
    refine ⟨hy,(C.bijective h y.2).injective ?_⟩
    exact (C.coord_spec h y.2 _).trans he
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  exact ⟨r,hr,fun p z hz => ht (mem_closedBall_zero_iff.mpr hz) _ (mem_univ p)⟩

end OneSided.CenteredFamily
