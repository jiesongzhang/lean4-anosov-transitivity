module

public import OneSided.BundleHolderLineModel
public import OneSided.BundleHolderAlphaClassification

/-!
# The stable and unstable dimensions are preserved

Bound the forward and backward ranks by the two graph dimensions
separately. Equality of ambient dimensions makes both bounds sharp.
The argument only uses the topological conjugacy in the classification.
-/

@[expose] public section
open Manifold Bundle Function Module
open scoped ContDiff
namespace OneSided
open TorusLine

theorem TorusLine.complementary {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A : X ≃L[ℝ] X} (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap) :
    IsCompl (bounded A) (bounded A.symm) := by
  refine ⟨Submodule.disjoint_def.mpr (fun _ hs hu => two_sided_zero hA hs hu),?_⟩
  rw [codisjoint_iff]
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr (split hA x)

namespace AnosovSplitting

variable {W H M X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem rank_of_linear_cover [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {L : X ≃L[ℝ] X} {q : X → M} (hq : IsLocalHomeomorph q) (hL : Semiconj q L f) (x : M) :
    finrank ℝ (bounded L) ≤ finrank ℝ (S x) := by
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := A.localCharts_alpha hf hi
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  obtain ⟨p,hp'⟩ := F.onto x
  have hd₁ := (ha'.stableFrame hs p).toLinearEquiv.finrank_eq
  rw [hp'] at hd₁
  obtain ⟨j,B,_,_,hc,hm⟩ := (A.charts hf.c1 (hf.inverse hi).c1 ha' hs hj' G).exists
  exact (rank_le_of_blocks hq hL B
    (B.horizontal_of_tangent I (fun y => (hc.center y).contMDiffAt) hm)).trans_eq hd₁

theorem model_ranks_smooth {n : ℕ} {Δ : Type} [Group Δ] {r : ℝ}
    (C : TorusClassification f n Δ r) (x : M) :
    finrank ℝ (bounded C.lift) = finrank ℝ (S x) ∧
      finrank ℝ (bounded C.lift.symm) = finrank ℝ (U x) := by
  let q := C.project ∘ modOne
  have hq : IsLocalHomeomorph q :=
    C.isCovering.isLocalHomeomorph.comp SpectrumBridge.modOne_local
  have h : Semiconj q C.lift f := by
    intro v
    change C.project (modOne (C.lift v)) = _
    rw [← C.linear_lift,C.intertwines _]
    rfl
  have h' : Semiconj q C.lift.symm f.symm := by
    intro v
    apply f.injective
    rw [← h,C.lift.apply_symm_apply,f.apply_symm_apply]
  have R := A.reverse (hf.c1.mdifferentiable one_ne_zero) hi
  have hS := A.rank_of_linear_cover hf hi hq h x
  have hU := R.rank_of_linear_cover (hf.inverse hi) (hf.c1.mdifferentiable one_ne_zero) hq h' x
  have hm := Submodule.finrank_add_eq_of_isCompl (complementary C.hyperbolic)
  have hm' := (Submodule.finrank_add_eq_of_isCompl (A.split x)).trans
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
  rw [show finrank ℝ (RealCoords n) = n by simp [RealCoords]] at hm
  have he := C.dimension I
  omega

end AnosovSplitting
end OneSided
