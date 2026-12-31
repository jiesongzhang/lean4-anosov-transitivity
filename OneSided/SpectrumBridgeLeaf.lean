module

public import OneSided.ChartVolume
public import OneSided.Equation11

/-!
# The derivative on a lifted stable leaf

The source point of the inverse disk is not the source point of the
forward cocycle. We derive both chart derivatives from the one-step
identity at the projected point and take the distortion supremum only
after identifying the full forward segment.
-/

@[expose] public section

open Metric Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace OneSided.SpectrumBridge

variable {M E W : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MetricSpace W] [MeasurableSpace W] {f : M → M}

/-- Leafwise inputs. The projection may wrap around the base. The
prefactor in the contraction is arbitrary, so no change of time or
adapted metric is required. -/
structure LiftedLeaf (C : Cocycle f E) (W : Type) [MetricSpace W] [MeasurableSpace W] where
  F : W ≃ₜ W
  p : W → M
  projects : Semiconj p F f
  seg : HasSegments W
  ρ : ℝ
  small : ρ ≤ 1/16
  c : W → OpenPartialHomeomorph E W
  frames : LeafFrames c ρ
  derivative : ∀ x, HasStrictFDerivAt ((c (F x)).symm ∘ F ∘ c x)
    (C.step (p x)).toContinuousLinearMap 0
  B : ℝ
  bound : 0 ≤ B
  θ : ℝ
  nonneg : 0 ≤ θ
  lt : θ < 1
  contract : ∀ (n : ℕ) x y, dist (F^[n] x) (F^[n] y) ≤ B * θ^n * dist x y

namespace LiftedLeaf

variable {C : Cocycle f E} (H : LiftedLeaf C W)

theorem origin (x : W) : (0 : E) ∈ (H.c x).source :=
  H.frames.source x (mem_ball_self (by linarith [H.frames.radius]))

theorem centered (x : W) : (H.c x).symm x = 0 := by
  have h := (H.c x).left_inv (H.origin x)
  rwa [H.frames.center] at h

theorem forward (n : ℕ) (x : W) :
    HasStrictFDerivAt ((H.c (H.F^[n] x)).symm ∘ H.F^[n] ∘ H.c x)
      (segment f C.step n (H.p x)).toContinuousLinearMap 0 := by
  induction n with
  | zero =>
    apply (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq
    exact ((H.c x).eventually_left_inverse (H.origin x)).mono (fun _ hv => hv.symm)
  | succ n ih =>
    rw [iterate_succ', comp_apply, segment, ← H.projects.iterate_right n x]
    have hd : HasStrictFDerivAt
        ((H.c (H.F (H.F^[n] x))).symm ∘ H.F ∘ H.c (H.F^[n] x))
        (C.step (H.p (H.F^[n] x))).toContinuousLinearMap
        (((H.c (H.F^[n] x)).symm ∘ H.F^[n] ∘ H.c x) 0) := by
      rw [comp_apply,comp_apply,H.frames.center,H.centered]
      exact H.derivative _
    apply (hd.comp 0 ih).congr_of_eventuallyEq
    have hc := ((H.F.continuous.iterate n).continuousAt.comp
      ((H.c x).continuousAt (H.origin x))).tendsto
    rw [comp_apply, H.frames.center] at hc
    filter_upwards [hc.eventually ((H.c (H.F^[n] x)).eventually_right_inverse
      (H.frames.center_target _))] with v hv
    simp only [comp_apply] at hv ⊢
    rw [hv]

theorem forward_norm (n : ℕ) (x : W) :
    ‖(segment f C.step n (H.p x)).toContinuousLinearMap‖ ≤ (33/32) * (H.B * (33/32)) := by
  let U := (H.c x).source ∩ (H.F^[n] ∘ H.c x) ⁻¹' (H.c (H.F^[n] x)).target
  have hc := ((H.F.continuous.iterate n).continuousAt.comp
    ((H.c x).continuousAt (H.origin x))).tendsto
  rw [comp_apply, H.frames.center] at hc
  have hU : U ∈ 𝓝 (0 : E) := inter_mem ((H.c x).open_source.mem_nhds (H.origin x))
    (hc.eventually ((H.c (H.F^[n] x)).open_target.eventually_mem (H.frames.center_target _)))
  have hl : LipschitzWith ⟨H.B,H.bound⟩ H.F^[n] := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact (H.contract n a b).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right H.bound (pow_le_one₀ H.nonneg H.lt.le)) dist_nonneg)
  have ht := (H.frames.coord (H.F^[n] x)).comp
    (hl.comp_lipschitzOnWith ((H.frames.param x).mono (show U ⊆ _ from inter_subset_left)))
    (fun _ h => h.2)
  exact ((H.forward n x).hasFDerivAt.le_of_lipschitzOn hU ht).trans (by
    erw [NNReal.coe_mul, NNReal.coe_mul]
    norm_num
    exact le_rfl)

/-- The inverse leaf derivative uses the forward orbit segment beginning
at the inverse image of the current chart center. -/
noncomputable def back (n : ℕ) (u : W) :=
  (segment f C.step n (H.p (H.F.symm^[n] u))).symm

theorem undo (n : ℕ) (u : W) : H.F^[n] (H.F.symm^[n] u) = u :=
  (show LeftInverse (⇑H.F) (⇑H.F.symm) from H.F.right_inv).iterate n u

theorem reverse (n : ℕ) (u : W) : H.F.symm^[n] (H.F^[n] u) = u :=
  (show LeftInverse (⇑H.F.symm) (⇑H.F) from H.F.left_inv).iterate n u

theorem backward (n : ℕ) (u : W) :
    HasStrictFDerivAt ((H.c (H.F.symm^[n] u)).symm ∘ H.F.symm^[n] ∘ H.c u)
      (H.back n u).toContinuousLinearMap 0 := by
  let x := H.F.symm^[n] u
  let g := (H.c x).symm ∘ H.F.symm^[n] ∘ H.c u
  have ht := ((H.F.symm.continuous.iterate n).continuousAt.comp
    ((H.c u).continuousAt (H.origin u))).tendsto
  rw [comp_apply,H.frames.center] at ht
  have h₀ : g 0 = 0 := by
    simp only [g,comp_apply,H.frames.center,x,H.centered]
  have hc : ContinuousAt g 0 := by
    rw [ContinuousAt,h₀]
    have hc := ((H.c x).symm.continuousAt (H.frames.center_target x)).tendsto
    rw [H.centered] at hc
    exact hc.comp ht
  have hd : HasStrictFDerivAt ((H.c u).symm ∘ H.F^[n] ∘ H.c x)
      (segment f C.step n (H.p x)).toContinuousLinearMap (g 0) := by
    rw [h₀]
    have h := H.forward n x
    rw [show H.F^[n] x = u from H.undo n u] at h
    exact h
  apply HasStrictFDerivAt.of_local_left_inverse hc hd
  filter_upwards [ht.eventually ((H.c x).eventually_right_inverse (H.frames.center_target x)),
    (H.c u).eventually_left_inverse (H.origin u)] with v hv hw
  simp only [comp_apply] at hv
  simp only [g,comp_apply,hv,H.undo,hw]

theorem distortion_back [CompactSpace M] (n : ℕ) (u : W) :
    distortion (H.back n u) ≤ C.Ks n := by
  unfold back distortion
  rw [ContinuousLinearEquiv.symm_symm,mul_comm]
  exact C.le_Ks n _

end LiftedLeaf
end OneSided.SpectrumBridge
