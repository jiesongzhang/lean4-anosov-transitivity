module

public import OneSided.LeafMeasureSum
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Intrinsic Hausdorff measure on the stable classes

Changing the base point of a stable leaf is an isometry. Its Hausdorff
measure therefore pushes forward to an ambient measure depending only
on the class. The intrinsic contraction and inverse Lipschitz estimates
give both one-step inequalities, with no differentiability hypotheses.
-/

@[expose] public section

open Set MeasureTheory Function Metric
open scoped ENNReal NNReal
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {x y : M}

namespace OrbitLeaf

noncomputable scoped instance measurableSpace : MeasurableSpace (OrbitLeaf A x) :=
  borel _

scoped instance borelSpace : BorelSpace (OrbitLeaf A x) := ⟨rfl⟩

/-- Rebase the actual points without changing distances. -/
def rebase (A : PathAtlas g) (h : Asymptotic g x y) : OrbitLeaf A x ≃ᵢ OrbitLeaf A y where
  toFun z := ⟨z.pt,A.trans h z.stable⟩
  invFun z := ⟨z.pt,A.trans (A.stableRel.iseqv.symm h) z.stable⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

theorem measurableEmbedding_pt [MeasurableSpace M] [BorelSpace M] :
    MeasurableEmbedding (pt : OrbitLeaf A x → M) :=
  continuous_pt.measurableEmbedding (fun _ _ h => OrbitLeaf.ext h)

end OrbitLeaf

open OrbitLeaf

namespace PathAtlas

/-- Local size assumptions concern only intrinsic balls, never an
ambient neighborhood. -/
structure HausdorffDisks (A : PathAtlas g) (d : ℕ) : Prop where
  finite : ∀ x, ∃ r : ℝ, 0 < r ∧
    Measure.hausdorffMeasure d (ball (center A x) r) ≠ ∞
  positive : ∀ x r, 0 < r → Measure.hausdorffMeasure d (ball (center A x) r) ≠ 0

variable [MeasurableSpace M] (A : PathAtlas g) (d : ℕ)

noncomputable def leafMass (x : M) : Measure M :=
  (Measure.hausdorffMeasure d).map (pt : OrbitLeaf A x → M)

variable [BorelSpace M]

theorem leafMass_apply (x : M) (s : Set M) :
    A.leafMass d x s = Measure.hausdorffMeasure d ((pt : OrbitLeaf A x → M) ⁻¹' s) :=
  measurableEmbedding_pt.map_apply _ _

theorem leafMass_disk (x : M) (r : ℝ) :
    A.leafMass d x (A.disk x r) = Measure.hausdorffMeasure d (ball (center A x) r) := by
  rw [A.leafMass_apply]
  congr 1
  ext z
  rw [mem_ball,dist_comm]
  exact ⟨fun hz => hz.2,fun hz => ⟨z.stable,hz⟩⟩

theorem leafMass_eq (h : Asymptotic g x y) : A.leafMass d x = A.leafMass d y := by
  ext s _
  rw [A.leafMass_apply,A.leafMass_apply,← (rebase A h).hausdorffMeasure_preimage]
  rfl

/-- The bound uses the inverse Lipschitz constant raised to the stable
dimension. It applies to every subset of the ambient space. -/
theorem leafMass_inverse (x : M) (s : Set M) :
    A.leafMass d x (g ⁻¹' s) ≤ ENNReal.ofReal (A.H ^ d) * A.leafMass d (g x) s := by
  rw [A.leafMass_apply,A.leafMass_apply]
  let L : ℝ≥0 := ⟨A.H,zero_le_one.trans A.H_ge⟩
  have h : LipschitzWith L (step A x).symm :=
    LipschitzWith.of_dist_le_mul fun p q => inverse_bound p q
  have he : (pt : OrbitLeaf A x → M) ⁻¹' g ⁻¹' s =
      (step A x).symm '' ((pt : OrbitLeaf A (g x) → M) ⁻¹' s) := by
    rw [Homeomorph.image_symm]
    rfl
  rw [he,ENNReal.ofReal_pow (zero_le_one.trans A.H_ge)]
  have hl := h.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    ((pt : OrbitLeaf A (g x) → M) ⁻¹' s)
  rw [ENNReal.rpow_natCast,← ENNReal.ofReal_coe_nnreal] at hl
  exact hl

theorem leafMass_forward (x : M) (s : Set M) :
    A.leafMass d (g x) (g '' s) ≤ ENNReal.ofReal (A.θ ^ d) * A.leafMass d x s := by
  rw [A.leafMass_apply,A.leafMass_apply]
  let L : ℝ≥0 := ⟨A.θ,A.nonneg⟩
  have h : LipschitzWith L (step A x) :=
    LipschitzWith.of_dist_le_mul fun p q => contract p q
  have he : (pt : OrbitLeaf A (g x) → M) ⁻¹' (g '' s) =
      step A x '' ((pt : OrbitLeaf A x → M) ⁻¹' s) := by
    rw [(step A x).image_eq_preimage_symm,g.image_eq_preimage_symm]
    rfl
  rw [he,ENNReal.ofReal_pow A.nonneg]
  have hl := h.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    ((pt : OrbitLeaf A x → M) ⁻¹' s)
  rw [ENNReal.rpow_natCast,← ENNReal.ofReal_coe_nnreal] at hl
  exact hl

variable {A d}

/-- All one-step measure estimates follow from the path atlas. -/
noncomputable def HausdorffDisks.volumes (h : A.HausdorffDisks d) : LeafVolumes A where
  ν := Quotient.lift (A.leafMass d) (fun _ _ h => A.leafMass_eq d h)
  finite := fun x => by
    obtain ⟨r,hr,hf⟩ := h.finite x
    exact ⟨r,hr,show A.leafMass d x (A.disk x r) ≠ ∞ from by rwa [A.leafMass_disk]⟩
  positive := fun x r hr => by
    change A.leafMass d x (A.disk x r) ≠ 0
    rw [A.leafMass_disk]
    exact h.positive x r hr
  H := A.H ^ d
  H_ge := one_le_pow₀ A.H_ge
  step := by
    intro x
    refine ⟨1,zero_lt_one,fun s _ _ => ⟨?_,?_⟩⟩
    · have hi := A.leafMass_inverse d (g.symm x) s
      rw [g.apply_symm_apply] at hi
      exact hi
    · intro hz
      have hf := A.leafMass_forward d x s
      rw [show A.leafMass d x s = 0 from hz,mul_zero,nonpos_iff_eq_zero] at hf
      exact hf

theorem HausdorffDisks.disk (h : A.HausdorffDisks d) (x : M) (r : ℝ) :
    h.volumes.total (A.disk x r) = Measure.hausdorffMeasure d (ball (center A x) r) :=
  (h.volumes.disk_eq x r).trans (A.leafMass_disk d x r)

end PathAtlas
end OneSided
