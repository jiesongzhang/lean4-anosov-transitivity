module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Envelopes of sequences of linear maps

For a pointwise bounded family, uniform boundedness gives a finite operator
bound in each fiber. The supremum of the lengths of the images is a
seminorm with that bound as its Lipschitz constant. Taking countable
suprema preserves measurability in the base.
-/

@[expose] public section

namespace OneSided

open Set

variable {M X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (T : ℕ → M → X →L[ℝ] X)

/-- The operator bound in a fiber. -/
noncomputable def envSize (x : M) : ℝ := ⨆ n : ℕ, ‖T n x‖

/-- Supremum of image lengths. This may vanish on the common kernel. -/
noncomputable def envNorm (x : M) (z : X) : ℝ := ⨆ n : ℕ, ‖T n x z‖

theorem envNorm_smul_abs (x : M) (z : X) (a : ℝ) :
    envNorm T x (a • z) = |a| * envNorm T x z := by
  simp only [envNorm, map_smul, norm_smul, Real.norm_eq_abs,
    Real.mul_iSup_of_nonneg (abs_nonneg a)]

theorem envNorm_smul (x : M) (z : X) (a : ℝ) (ha : 0 ≤ a) :
    envNorm T x (a • z) = a * envNorm T x z := by
  rw [envNorm_smul_abs, abs_of_nonneg ha]

variable {T}

/-- Banach–Steinhaus, applied independently at a single base point. -/
theorem envSize_bddAbove [CompleteSpace X] {x : M}
    (h : ∀ z : X, BddAbove (range fun n => ‖T n x z‖)) :
    BddAbove (range fun n => ‖T n x‖) := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun n => T n x) (fun z => by
    simpa only [bddAbove_def, forall_mem_range] using h z)
  exact ⟨C,forall_mem_range.mpr hC⟩

section Bounds

variable (hfin : ∀ x, BddAbove (range fun n => ‖T n x‖))
include hfin

theorem le_envSize (n : ℕ) (x : M) : ‖T n x‖ ≤ envSize T x :=
  le_ciSup (hfin x) n

theorem envSize_nonneg (x : M) : 0 ≤ envSize T x :=
  (norm_nonneg _).trans (le_envSize hfin 0 x)

theorem envNorm_le (x : M) (z : X) : envNorm T x z ≤ envSize T x * ‖z‖ :=
  ciSup_le fun n => ((T n x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (le_envSize hfin n x) (norm_nonneg z))

theorem envNorm_bddAbove (x : M) (z : X) : BddAbove (range fun n => ‖T n x z‖) :=
  ⟨envSize T x * ‖z‖, forall_mem_range.mpr fun n => ((T n x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (le_envSize hfin n x) (norm_nonneg z))⟩

theorem le_envNorm (n : ℕ) (x : M) (z : X) : ‖T n x z‖ ≤ envNorm T x z :=
  le_ciSup (envNorm_bddAbove hfin x z) n

theorem envNorm_nonneg (x : M) (z : X) : 0 ≤ envNorm T x z :=
  (norm_nonneg _).trans (le_envNorm hfin 0 x z)

theorem envNorm_add (x : M) (y z : X) :
    envNorm T x (y + z) ≤ envNorm T x y + envNorm T x z := by
  refine ciSup_le fun n => ?_
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (le_envNorm hfin n x y) (le_envNorm hfin n x z))

theorem envNorm_sub (x : M) (y z : X) :
    |envNorm T x y - envNorm T x z| ≤ envSize T x * ‖y - z‖ := by
  have aux (u v : X) : envNorm T x u - envNorm T x v ≤ envSize T x * ‖u - v‖ := by
    apply sub_le_iff_le_add.mpr
    calc
      _ = envNorm T x (u - v + v) := by rw [sub_add_cancel]
      _ ≤ _ := (envNorm_add hfin x (u - v) v).trans
        (add_le_add_left (envNorm_le hfin x (u - v)) _)
  exact abs_sub_le_iff.mpr ⟨aux y z, by rw [norm_sub_rev]; exact aux z y⟩

theorem envNorm_continuous (x : M) : Continuous (envNorm T x) := by
  suffices LipschitzWith ⟨envSize T x, envSize_nonneg hfin x⟩ (envNorm T x) from
    this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq, dist_eq_norm]
  exact envNorm_sub hfin x y z

end Bounds

variable [MeasurableSpace M]

theorem envSize_measurable (ht : ∀ n, Measurable (T n)) : Measurable (envSize T) :=
  Measurable.iSup (f := fun n x => ‖T n x‖) fun n => continuous_norm.measurable.comp (ht n)

theorem envNorm_measurable (ht : ∀ n, Measurable (T n)) (z : X) :
    Measurable (fun x => envNorm T x z) :=
  Measurable.iSup (f := fun n x => ‖T n x z‖) fun n =>
    (continuous_norm.comp (ContinuousLinearMap.apply ℝ X z).continuous).measurable.comp (ht n)

end OneSided
