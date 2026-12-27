module

public import OneSided.Rescale
public import OneSided.Distortion
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The three derivatives of a transported patch

Use coordinates centered at each source point and at its image. The
local map factors into a backward iterate, a short holonomy and a
forward iterate. The derivative of the composition is obtained by the
chain rule in these coordinates. The energy input can then be used at
any pair of valid uniform bounds, with no choice of a maximizing point.
-/

@[expose] public section

open Metric Set
open scoped Topology

namespace OneSided.Charts

variable {d : ℕ} {D : ℕ → ℝ} {S Y : Type} [MetricSpace S] [MetricSpace Y]

/-- The domain and target charts identify the two tangent spaces with
the same normed fiber. The three maps in `factors` need only agree with
the composite near the chart origin. The outer map `F` is the original
slide and `targetMap` is the slide viewed at backward time k. -/
structure PatchData (G : Charts d D) (n j k : ℕ) (F : S → Y) (x : S) (r : ℝ) where
  a : G.α
  small : G.small n a
  targetMap : S → (G.patch a).Y
  core : MapsTo targetMap (closedBall x (r / 2)) (G.patch a).core
  full : MapsTo targetMap (closedBall x r) (G.patch a).full
  contract : ∀ w ∈ closedBall x (r / 2), dist (F w) (F x) ≤ dist (targetMap w) (targetMap x)
  E : Type
  [normed : NormedAddCommGroup E]
  [linear : NormedSpace ℝ E]
  [nontrivial : Nontrivial E]
  dimension : Module.finrank ℝ E = d
  sourceChart : S → OpenPartialHomeomorph E S
  targetChart : S → OpenPartialHomeomorph (G.patch a).Y E
  centered : ∀ w ∈ closedBall x r,
    0 ∈ (sourceChart w).source ∧ sourceChart w 0 = w ∧
    targetMap w ∈ (targetChart w).source ∧ targetChart w (targetMap w) = 0
  backward : S → E ≃L[ℝ] E
  holonomy : S → E ≃L[ℝ] E
  forward : S → E ≃L[ℝ] E
  factors : ∀ w ∈ closedBall x r, ∃ u v z : E → E,
    HasFDerivAt u (backward w).toContinuousLinearMap 0 ∧
    HasFDerivAt v (holonomy w).toContinuousLinearMap (u 0) ∧
    HasFDerivAt z (forward w).toContinuousLinearMap (v (u 0)) ∧
    (targetChart w ∘ targetMap ∘ sourceChart w) =ᶠ[𝓝 0] z ∘ v ∘ u
  bounds : ∀ w ∈ closedBall x r,
    distortion (backward w) ≤ D j ∧ distortion (holonomy w) ≤ G.A ∧
    distortion (forward w) ≤ D j ∧
    ‖(backward w).symm.toContinuousLinearMap‖ ≤ G.H ^ j ∧
    ‖(holonomy w).symm.toContinuousLinearMap‖ ≤ G.A ∧
    ‖(forward w).symm.toContinuousLinearMap‖ ≤ G.H ^ (j - k)
  energy : ∀ K L : ℝ, (∀ w ∈ closedBall x r, ∃ T : E ≃L[ℝ] E,
    HasFDerivAt (targetChart w ∘ targetMap ∘ sourceChart w) T.toContinuousLinearMap 0 ∧
    distortion T ≤ K ∧ 2 + ‖T.symm.toContinuousLinearMap‖ / r ≤ L) →
    EnergyData d G.A K L G.ρ (G.patch a).core (G.patch a).full

namespace PatchData

attribute [local instance] normed linear nontrivial

variable {G : Charts d D} {n j k : ℕ} {F : S → Y} {x : S} {r : ℝ}
    (P : G.PatchData n j k F x r)

/-- Composition in orbit order. -/
def derivative (w : S) : P.E ≃L[ℝ] P.E :=
  ((P.backward w).trans (P.holonomy w)).trans (P.forward w)

theorem chain {w : S} (hw : w ∈ closedBall x r) :
    HasFDerivAt (P.targetChart w ∘ P.targetMap ∘ P.sourceChart w)
      (P.derivative w).toContinuousLinearMap 0 := by
  obtain ⟨u, v, z, hu, hv, hz, heq⟩ := P.factors w hw
  exact (hz.comp 0 (hv.comp 0 hu)).congr_of_eventuallyEq heq

theorem distortion_bound {w : S} (hw : w ∈ closedBall x r) :
    distortion (P.derivative w) ≤ D j * G.A * D j := by
  obtain ⟨hb, hh, hf, _⟩ := P.bounds w hw
  have hD := zero_le_one.trans (G.lower j)
  have hA := zero_le_one.trans G.A_ge
  have h₁ := (distortion_trans (P.backward w) (P.holonomy w)).trans
    (mul_le_mul hb hh (zero_le_one.trans (distortion_ge_one _)) hD)
  exact (distortion_trans _ (P.forward w)).trans
    (mul_le_mul h₁ hf (zero_le_one.trans (distortion_ge_one _)) (mul_nonneg hD hA))

theorem inverse_bound {w : S} (hw : w ∈ closedBall x r) :
    ‖(P.derivative w).symm.toContinuousLinearMap‖ ≤ G.H ^ j * G.A * G.H ^ (j - k) := by
  obtain ⟨_, _, _, hb, hh, hf⟩ := P.bounds w hw
  have hH := zero_lt_one.trans_le G.H_ge
  have hA := zero_lt_one.trans_le G.A_ge
  have h₁ := ((P.backward w).symm.toContinuousLinearMap.opNorm_comp_le
    (P.holonomy w).symm.toContinuousLinearMap).trans
      (mul_le_mul hb hh (norm_nonneg _) (by positivity))
  exact (((P.backward w).trans (P.holonomy w)).symm.toContinuousLinearMap.opNorm_comp_le
    (P.forward w).symm.toContinuousLinearMap).trans
      (mul_le_mul h₁ hf (norm_nonneg _) (by positivity))

include P in
/-- The uniform scalar bounds supplied to the energy argument control the
actual derivative at every point of the source disk. -/
theorem germ {w : S} {v : ℝ} (hr : 0 < r) (hw : dist w x ≤ r / 2)
    (hv : v ≤ dist (F w) (F x)) : G.Germ n j k r v := by
  have hD := zero_lt_one.trans_le (G.lower j)
  have hA := zero_lt_one.trans_le G.A_ge
  have hH := zero_lt_one.trans_le G.H_ge
  refine ⟨P.a, D j, G.A, D j, G.H ^ j, G.A, G.H ^ (j - k), P.small,
    hD.le, hA.le, hD.le, by positivity, hA.le, by positivity,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · intro K L hK hL
    refine P.energy K L ?_
    intro p hp
    refine ⟨P.derivative p, P.chain hp, (P.distortion_bound hp).trans hK, ?_⟩
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right (P.inverse_bound hp) hr.le)).trans hL
  · have hmem := mem_closedBall.mpr hw
    exact ⟨P.targetMap w, P.core hmem, P.targetMap x,
      P.core (mem_closedBall_self (by positivity)), hv.trans (P.contract w hmem)⟩

end PatchData
end OneSided.Charts
