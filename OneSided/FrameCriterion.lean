module

public import OneSided.FrameSplitting
public import OneSided.JumpChords
public import OneSided.RiemannianTransitivity

/-!
# Transitivity using a compact family of adapted charts

The hypotheses concern the actual derivative, charts and their
inverses. The two horizontal regularity estimates use only exact
steps and two coordinates of the same point. No preselected labels,
changes of frames or linear maps at jumps enter the statement.
-/

@[expose] public section
open Manifold Filter Function Bundle Topology Set
open scoped NNReal

namespace OneSided.FrameAtlas

variable {M T E V : Type} [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {F : FrameAtlas M T E V}

/-- The estimates use the horizontal row only. For the second estimate,
one isometry must work for every common point of the two small charts. -/
structure Horizontal (F : FrameAtlas M T E V) (f : M ≃ₜ M) where
  r : ℝ
  K : ℝ
  α : ℝ
  pos : 0 < r
  nonneg : 0 ≤ K
  positive : 0 < α
  derivative : ∀ p q, f (F.π p) = F.π q → ∀ z, ‖z‖ ≤ r →
    ‖(ContinuousLinearMap.fst ℝ E V).comp (F.D f p q z) -
      (ContinuousLinearMap.fst ℝ E V).comp (F.D f p q 0)‖ ≤ K * ‖z‖ ^ α
  compare : ∀ p q, ∃ O : E ≃ₗᵢ[ℝ] E, ∀ x, dist x (F.π p) < r → dist x (F.π q) < r →
    dist (F.χ q x).1 (O (F.χ p x).1) ≤ K * dist (F.π p) (F.π q) ^ α

variable [FiniteDimensional ℝ E] [CompactSpace M]

theorem Horizontal.chords (G : F.Horizontal f) (s : M → T) (hs : RightInverse s F.π)
    (B : BlockCharts f E V) (hd : B.D = fun x y => F.D f (s x) (s y))
    (hψ : B.ψ = fun x y => F.step f (s x) (s y)) :
    ∃ J : M → M → E ≃ₗᵢ[ℝ] E, Nonempty (B.HolderChords J) := by
  classical
  choose O hO using G.compare
  let J (x y : M) := if x = y then LinearIsometryEquiv.refl ℝ E else (O (s x) (s y)).symm
  refine ⟨J,BlockCharts.JumpChords.holder ?_⟩
  refine ⟨G.r,G.K,G.α,G.pos,G.nonneg,G.positive,?_,?_⟩
  · intro x z hz
    have he : f (F.π (s x)) = F.π (s (f x)) := by rw [hs _,hs _]
    have heq : (B.stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V) =
        (ContinuousLinearMap.fst ℝ E V).comp (F.D f (s x) (s (f x)) 0) := by
      have h := (B.derivative_at_center x).fderiv
      rw [hψ] at h
      unfold D
      rw [h]
      rfl
    rw [hd,heq]
    exact G.derivative _ _ he z hz
  · intro a x y hx hy
    by_cases hxy : x = y
    · subst y
      simp [J,Real.zero_rpow G.positive.ne']
      rfl
    have h := hO (s x) (s y) (f a) (by rwa [hs x]) (by rwa [hs y])
    rw [hs x,hs y] at h
    simp only [hψ,step,comp_apply,F.center,hs a,J,ite_eq_right hxy,ite_eq_left rfl,
      LinearIsometryEquiv.symm_symm]
    exact h

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {a : ℝ≥0}

omit [CompactSpace M] [FiniteDimensional ℝ E] in
private theorem cast_norm {x y : M} (he : x = y) (v : TangentSpace I x) :
    ‖tangentSpaceCast I x y v‖ = ‖v‖ := by subst y; rfl

omit [CompactSpace M] [FiniteDimensional ℝ E] in
theorem Adapted.normalize (A : F.Adapted I S U) (s : M → T) (B : BlockCharts f E V)
    (hb : B.φ = F.φ ∘ s) : B.HorizontalNorm I := by
  intro x u
  have h := A.normS (s x) u
  unfold frame at h
  rw [cast_norm (F.center _)] at h
  unfold BlockCharts.tangent
  rw [cast_norm (B.center _),hb]
  exact h

variable [FiniteDimensional ℝ V] [CompactSpace T] [ConnectedSpace M]
    (A : F.Adapted I S U) (h : F.Smooth I) (G : F.Horizontal f)
    (hj : F.Joint f) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (H₁ : Estimates I f S U a)

include A h G hj hf hi H₁

theorem Adapted.realize :
    ∃ (B : BlockCharts f E V) (J : M → M → E ≃ₗᵢ[ℝ] E),
      Nonempty (B.HolderChords J) ∧ B.LocalCoordinates I ∧ B.HorizontalNorm I := by
  obtain ⟨s,hs⟩ := F.onto.hasRightInverse
  have hd := A.diagonal h hf (hi.mdifferentiable one_ne_zero) H₁
  obtain ⟨B,hb,hD,hψ⟩ := F.blocks s hs hd hj (h.steps hf)
  obtain ⟨J,hJ⟩ := G.chords s hs B hD hψ
  refine ⟨B,J,hJ,⟨F.d,F.radius,?_⟩,A.normalize s B hb⟩
  rw [hb]
  exact fun x z hz => h (s x) z hz

variable [FiniteDimensional ℝ W] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem Adapted.transitive
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Transitive f := by
  obtain ⟨B,J,⟨g⟩,hc,hm⟩ := A.realize h G hj hf hi H₁
  exact B.transitive_of_riemannian g hc hm hf hi rate

end OneSided.FrameAtlas
