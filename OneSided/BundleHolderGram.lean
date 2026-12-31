module

public import OneSided.BundleHolderLocal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gram operators for a Hölder family of columns

Bilinear forms and columns may both vary. All operations used to
construct the associated endomorphism are smooth.
-/

@[expose] public section
noncomputable section
open Filter Topology InnerProductSpace
open scoped InnerProduct
namespace OneSided.BundleHolder

variable {X E W : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : X}

theorem LocalHolder.flip {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : X → E →L[ℝ] F →L[ℝ] W} (hm : LocalHolder m x) :
    LocalHolder (fun y => (m y).flip) x := by
  let L := ContinuousLinearMap.flipₗᵢ ℝ E F W
  obtain ⟨C,α,hC,hα,hα',h⟩ := hm
  refine ⟨C,α,hC,hα,hα',?_⟩
  filter_upwards [h] with t ht
  exact (L.dist_map (m t.2) (m t.1)).trans_le ht

variable [CompleteSpace E]

def gram (m : W →L[ℝ] W →L[ℝ] ℝ) (F : E →L[ℝ] W) : E →L[ℝ] E :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((m.comp F).flip.comp F).flip)

theorem gram_inner (m : W →L[ℝ] W →L[ℝ] ℝ) (F : E →L[ℝ] W) (u v : E) :
    inner ℝ (gram m F u) v = m (F u) (F v) :=
  toDual_symm_apply

theorem gram_holder {m : X → W →L[ℝ] W →L[ℝ] ℝ} {F : X → E →L[ℝ] W}
    (hm : LocalHolder m x) (hF : LocalHolder F x) :
    LocalHolder (fun y => gram (m y) (F y)) x :=
  (LocalHolder.const (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (((hm.clm_comp hF).flip.clm_comp hF).flip)

theorem gram_id {m : W →L[ℝ] W →L[ℝ] ℝ} {F : E →L[ℝ] W}
    (his : ∀ u v, m (F u) (F v) = inner ℝ u v) : gram m F = 1 := by
  ext u
  apply ext_inner_right ℝ
  intro v
  rw [gram_inner,his]
  rfl

theorem gram_adjoint {m : W →L[ℝ] W →L[ℝ] ℝ} (F : E →L[ℝ] W)
    (hs : ∀ u v, m u v = m v u) : (gram m F)† = gram m F := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [gram_inner,real_inner_comm,gram_inner,hs]

end OneSided.BundleHolder

