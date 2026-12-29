module

public import OneSided.BlockPowers
public import OneSided.DirectMixing

/-!
# Direct mixing from the derivative in block charts

The distortion is tested only on the horizontal derivative. If the
local geometry uses an iterate, an identification at a single block
length suffices to move the limit from the original time scale.
-/

@[expose] public section
open Function Filter Topology
namespace OneSided

variable {M S U : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] {g f : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [Nontrivial S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {N : ℕ}

namespace BlockCharts

omit [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ S] [Nontrivial S] [FiniteDimensional ℝ U] in
/-- It suffices to check agreement with the original cocycle for just one
block. This identity uses the same starting point and segment for the inverse. -/
theorem segment_power (B : BlockCharts (power f N) S U) (C : Cocycle (⇑f) S)
    (he : ∀ x, B.stable x = segment f C.step N x) (n : ℕ) (x : M) :
    B.stableDerivative n x = segment f C.step (N*n) x := by
  rw [B.stableDerivative_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment, ih, he, Nat.mul_succ, segment_add, iterate_mul]
    rfl

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] in
/-- No regularity of frames for the iterate is needed to transfer the
one-sided limit along this identity. -/
theorem zeroRate_of_power (B : BlockCharts (power f N) S U) (C : Cocycle (⇑f) S)
    (hN : 0 < N) (he : ∀ x, B.stable x = segment f C.step N x) (h : C.Equation11) :
    B.ZeroRate := by
  have ht := ((C.equation11_iff_multiples hN).mp h).const_mul (N : ℝ)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [B.segment_power C he, Cocycle.Ks, Nat.cast_mul]
  have hp : (N : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, mul_div_mul_left _ _ hp]

variable [Nontrivial M] [MeasurableSpace M] [BorelSpace M]
  (B : BlockCharts g S U) (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
  (gap : B.Gap) (J : M → M → S ≃ₗᵢ[ℝ] S)
  (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)

/-- Direct mixing under the same measured inputs as block transitivity. -/
theorem mixing (I : B.Slides hf hi gap J hJ) (h : B.ZeroRate) : Mixing g :=
  ((B.pair hf hi gap).forward.brackets
    ((B.pair hf hi gap).forward.paired (B.pair hf hi gap).backward B.shadowing)).mixing_of_transitive
      (B.transitive hf hi gap J hJ I h)

/-- No numerical gap in the one-step ambient metric. Both atlases and
the positive iterate have already been chosen from the local geometry. -/
theorem mixing_of_adapted (I : (B.adapted hf hi).pair.Slides (B.cocycle J hJ))
    (h : B.ZeroRate) : Mixing g :=
  mixing_of_zero_rate (B.cocycle J hJ) (B.adapted hf hi).positive
    (I.inputs (B.cocycle J hJ) (B.adapted hf hi).pair.fixed).geometry
    ((B.equation11_iff J hJ).mpr h)

end BlockCharts

variable [Nontrivial M] [MeasurableSpace M] [BorelSpace M]

/-- A positive iterate with a single stable-block identification.
The full derivative on the opposite bundle has no distortion hypothesis. -/
theorem mixing_of_block_charts (C : Cocycle (⇑f) S) (hN : 0 < N)
    (B : BlockCharts (power f N) S U) (hf : LocallyLipschitz (power f N))
    (hi : LocallyLipschitz (power f N).symm) (gap : B.Gap)
    (J : M → M → S ≃ₗᵢ[ℝ] S)
    (hJ : FiberCocycle.ContinuousInFrames (g := ⇑(power f N)) (V := fun _ => S) B.stable J)
    (he : ∀ x, B.stable x = segment f C.step N x)
    (I : B.Slides hf hi gap J hJ) (h : C.Equation11) : Mixing f :=
  mixing_of_iterate hN (B.mixing hf hi gap J hJ I (B.zeroRate_of_power C hN he h))

end OneSided
