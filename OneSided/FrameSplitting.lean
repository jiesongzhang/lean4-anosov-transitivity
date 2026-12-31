module

public import OneSided.FrameDifferential

/-!
# One-step estimates on invariant tangent spaces

The two tangent subspaces may have different contraction rates. The
centering and normalization of a frame are purely first-order data.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology Metric Set
open scoped NNReal

namespace OneSided.FrameAtlas
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {F : FrameAtlas M T E V}

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {a : ℝ≥0}

structure Adapted (F : FrameAtlas M T E V) (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop where
  horizontal : ∀ p z, F.frame I p z ∈ S (F.π p) ↔ z.2 = 0
  vertical : ∀ p z, F.frame I p z ∈ U (F.π p) ↔ z.1 = 0
  normS : ∀ p u, ‖F.frame I p (u,0)‖ = ‖u‖
  normU : ∀ p v, ‖F.frame I p (0,v)‖ = ‖v‖

structure Estimates (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] (f : M ≃ₜ M)
    (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) (a : ℝ≥0) : Prop where
  lt : a < 1
  stable : ∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x) ∧
    ‖mfderiv I I f x v‖ ≤ a * ‖v‖
  unstable : ∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x) ∧
    ‖v‖ ≤ a * ‖mfderiv I I f x v‖

private theorem transfer {x y : M} (he : x = y) (v : TangentSpace I x)
    (h : v ∈ S x) : tangentSpaceCast I x y v ∈ S y ∧ ‖tangentSpaceCast I x y v‖ = ‖v‖ := by
  subst y
  exact ⟨h,rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem Adapted.diagonal (A : F.Adapted I S U) (h : F.Smooth I)
    (hf : ContMDiff I I 1 f) (hi : MDifferentiable I I f.symm)
    (H : Estimates I f S U a) : F.Diagonal f a := by
  refine ⟨H.lt,fun p q he => ?_⟩
  have hin : Injective (F.D f p q 0) := by
    intro u v huv
    apply h.injective p
    apply (stableSpace.ambient (hf.mdifferentiable one_ne_zero) hi 1 (F.π p)).injective
    have ht := congrArg (F.frame I q) huv
    rw [← h.derivative hf he,← h.derivative hf he] at ht
    exact ht
  apply invariant_blocks _ hin
  · intro u
    obtain ⟨hs,hn⟩ := H.stable _ _ ((A.horizontal p (u,0)).mpr rfl)
    obtain ⟨hs',hn'⟩ := transfer (S := S) he _ hs
    rw [h.derivative hf he,A.horizontal] at hs'
    rw [h.derivative hf he] at hn'
    rw [← hn',A.normS] at hn
    have heq : F.D f p q 0 (u,0) = ((F.D f p q 0 (u,0)).1,0) := Prod.ext rfl hs'
    rw [heq,A.normS] at hn
    exact ⟨hs',hn⟩
  · intro v
    obtain ⟨hs,hn⟩ := H.unstable _ _ ((A.vertical p (0,v)).mpr rfl)
    obtain ⟨hs',hn'⟩ := transfer (S := U) he _ hs
    rw [h.derivative hf he,A.vertical] at hs'
    rw [h.derivative hf he] at hn'
    rw [← hn',A.normU] at hn
    have heq : F.D f p q 0 (0,v) = (0,(F.D f p q 0 (0,v)).2) := Prod.ext hs' rfl
    rw [heq,A.normU] at hn
    exact ⟨hs',hn⟩

end OneSided.FrameAtlas
