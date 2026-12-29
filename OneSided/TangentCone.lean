module

public import OneSided.ConeRates
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local hyperbolicity from the derivative in charts

Apply a local expansion test to the map `x ↦ (g⁻¹ x, g x)` with the max
metric on the target. We need a lower bound on its derivative that exceeds
the loss from the two charts. Strict differentiability gives the comparison
for all pairs of nearby points and also supplies the upper Lipschitz bound.
The chart models, constants and neighborhoods may all depend on the center.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal
namespace OneSided

variable {M N : Type} [MetricSpace M] [MetricSpace N]

/-- Only the metric bounds on the chart and its inverse are needed.
The coordinates outside the specified neighborhood play no role. -/
structure MetricCoordinates (x : M) (E : Type) [MetricSpace E] where
  coord : M → E
  carrier : Set M
  near : carrier ∈ 𝓝 x
  A : ℝ≥0
  B : ℝ≥0
  pos : 0 < A
  inv_pos : 0 < B
  chart : LipschitzOnWith A coord carrier
  inverse : ∀ y ∈ carrier, ∀ z ∈ carrier, dist y z ≤ B * dist (coord y) (coord z)

theorem MetricCoordinates.max_product {a b c d : ℝ} {A B : ℝ≥0}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : a ≤ A * c) (hb : b ≤ B * d) :
    max a b ≤ (↑(max A B) : ℝ) * max c d :=
  max_le (ha.trans (mul_le_mul (NNReal.coe_le_coe.mpr (le_max_left _ _))
    (le_max_left _ _) hc (NNReal.coe_nonneg _)))
    (hb.trans (mul_le_mul (NNReal.coe_le_coe.mpr (le_max_right _ _))
      (le_max_right _ _) hd (NNReal.coe_nonneg _)))

/-- Product charts use the larger of the two metric constants. -/
noncomputable def MetricCoordinates.prod {x : M} {y : N} {E F : Type}
    [MetricSpace E] [MetricSpace F] (X : MetricCoordinates x E) (Y : MetricCoordinates y F) :
    MetricCoordinates (x,y) (E × F) where
  coord p := (X.coord p.1, Y.coord p.2)
  carrier := X.carrier ×ˢ Y.carrier
  near := prod_mem_nhds X.near Y.near
  A := max X.A Y.A
  B := max X.B Y.B
  pos := X.pos.trans_le (le_max_left _ _)
  inv_pos := X.inv_pos.trans_le (le_max_left _ _)
  chart := LipschitzOnWith.of_dist_le_mul fun p hp q hq =>
    MetricCoordinates.max_product dist_nonneg dist_nonneg (X.chart.dist_le_mul p.1 hp.1 q.1 hq.1)
      (Y.chart.dist_le_mul p.2 hp.2 q.2 hq.2)
  inverse p hp q hq := MetricCoordinates.max_product dist_nonneg dist_nonneg (X.inverse p.1 hp.1 q.1 hq.1)
    (Y.inverse p.2 hp.2 q.2 hq.2)

/-- A chart expression for a map whose derivative expands more than
the coordinate changes can lose. No local surjectivity is required. -/
structure ExpandingChart (f : M → N) (x : M) where
  E : Type
  F : Type
  [normedE : NormedAddCommGroup E]
  [linearE : NormedSpace ℝ E]
  [normedF : NormedAddCommGroup F]
  [linearF : NormedSpace ℝ F]
  src : MetricCoordinates x E
  dst : MetricCoordinates (f x) F
  map : E → F
  agree : ∀ᶠ y in 𝓝 x, map (src.coord y) = dst.coord (f y)
  L : E →L[ℝ] F
  deriv : HasStrictFDerivAt map L (src.coord x)
  rate : ℝ
  margin : (src.B : ℝ) * dst.A < rate
  lower : ∀ v, rate * ‖v‖ ≤ ‖L v‖

attribute [instance] ExpandingChart.normedE ExpandingChart.linearE
  ExpandingChart.normedF ExpandingChart.linearF

namespace ExpandingChart

/-- A strict lower bound for the derivative persists for secants
after any positive loss in the expansion factor. -/
theorem secants {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {L : E →L[ℝ] F}
    {x : E} {c r : ℝ} (hφ : HasStrictFDerivAt φ L x)
    (hL : ∀ v, r * ‖v‖ ≤ ‖L v‖) (hc : c < r) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s, c * dist y z ≤ dist (φ y) (φ z) := by
  obtain ⟨s,hs,hx,hsub⟩ := exists_nhds_square (hφ.isLittleO.def (sub_pos.mpr hc))
  refine ⟨s,hs.mem_nhds hx,fun y hy z hz => ?_⟩
  have h : ‖φ y - φ z - L (y - z)‖ ≤ (r-c) * ‖y-z‖ := hsub (mk_mem_prod hy hz)
  have hb := (hL (y-z)).trans (norm_le_insert (φ y - φ z) (L (y-z)))
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [h,hb]

variable {f : M → N} {x : M}

/-- Both metric bounds on a common neighborhood, with constants expressed
in the original metrics. -/
theorem bounds (D : ExpandingChart f x) (hf : ContinuousAt f x) :
    ∃ K : ℝ≥0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ s ∈ 𝓝 x, LipschitzOnWith K f s ∧
      ∀ y ∈ s, ∀ z ∈ s, dist y z ≤ θ * dist (f y) (f z) := by
  obtain ⟨c,hc,hr⟩ := exists_between D.margin
  have hp := mul_pos (NNReal.coe_pos.mpr D.src.inv_pos) (NNReal.coe_pos.mpr D.dst.pos)
  have cpos := hp.trans hc
  obtain ⟨t,ht,ht'⟩ := secants D.deriv D.lower hr
  obtain ⟨K,u,hu,hu'⟩ := D.deriv.exists_lipschitzOnWith
  have hs := D.src.chart.continuousOn.continuousAt D.src.near
  let s := {y : M | y ∈ D.src.carrier ∧ f y ∈ D.dst.carrier ∧
    D.map (D.src.coord y) = D.dst.coord (f y) ∧ D.src.coord y ∈ t ∧ D.src.coord y ∈ u}
  have hnear : s ∈ 𝓝 x := inter_mem D.src.near (inter_mem (hf D.dst.near)
    (inter_mem D.agree (inter_mem (hs ht) (hs hu))))
  refine ⟨D.dst.B * K * D.src.A, ((D.src.B : ℝ) * D.dst.A) / c,
    div_pos hp cpos, (div_lt_one cpos).mpr hc, s, hnear, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    rintro y ⟨hy,hy',ey,_,uy⟩ z ⟨hz,hz',ez,_,uz⟩
    apply (D.dst.inverse _ hy' _ hz').trans
    rw [← ey, ← ez, NNReal.coe_mul, NNReal.coe_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hu'.dist_le_mul _ uy _ uz).trans
      (mul_le_mul_of_nonneg_left (D.src.chart.dist_le_mul _ hy _ hz) K.coe_nonneg))
      D.dst.B.coe_nonneg
  · rintro y ⟨hy,hy',ey,ty,_⟩ z ⟨hz,hz',ez,tz,_⟩
    have he := ht' _ ty _ tz
    rw [ey,ez] at he
    apply (D.src.inverse _ hy _ hz).trans
    rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ D.src.B.coe_nonneg
    rw [le_div_iff₀ cpos, mul_comm]
    exact he.trans (D.dst.chart.dist_le_mul _ hy' _ hz')

/-- Use the stable projection at the past point and the unstable projection
at the future point. Pulling the two components back gives the splitting at
the center. The two contraction estimates need only hold on these images.
The rate `r` can be any number above the chart loss and at most the reciprocal
of the sum of the two contraction costs. -/
noncomputable def of_splitting {g : M ≃ₜ M}
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (X : MetricCoordinates x E) (Y : MetricCoordinates (g.symm x) F)
    (Z : MetricCoordinates (g x) G) (a : E → F) (b : E → G)
    (ha : ∀ᶠ y in 𝓝 x, a (X.coord y) = Y.coord (g.symm y))
    (hb : ∀ᶠ y in 𝓝 x, b (X.coord y) = Z.coord (g y))
    (A : E ≃L[ℝ] F) (B : E ≃L[ℝ] G)
    (da : HasStrictFDerivAt a A.toContinuousLinearMap (X.coord x))
    (db : HasStrictFDerivAt b B.toContinuousLinearMap (X.coord x))
    (P : F →L[ℝ] F) (Q : G →L[ℝ] G)
    (split : ∀ v, A.symm (P (A v)) + B.symm (Q (B v)) = v)
    {σ τ r : ℝ} (hs : 0 ≤ σ) (hu : 0 ≤ τ)
    (stable : ∀ w, ‖A.symm (P w)‖ ≤ σ * ‖P w‖)
    (unstable : ∀ w, ‖B.symm (Q w)‖ ≤ τ * ‖Q w‖)
    (hr : (X.B : ℝ) * ↑(max Y.A Z.A) < r)
    (cost : r * (σ * ‖P‖ + τ * ‖Q‖) ≤ 1) :
    ExpandingChart (fun y => (g.symm y, g y)) x where
  E := E
  F := F × G
  src := X
  dst := Y.prod Z
  map v := (a v,b v)
  agree := by
    filter_upwards [ha,hb] with y h₁ h₂
    exact Prod.ext h₁ h₂
  L := A.toContinuousLinearMap.prod B.toContinuousLinearMap
  deriv := da.prodMk db
  rate := r
  margin := hr
  lower v := by
    have h₁ : ‖A.symm (P (A v))‖ ≤ σ * ‖P‖ * ‖(A v,B v)‖ := by
      rw [mul_assoc]
      exact (stable _).trans (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (A v,B v)) (norm_nonneg _))) hs)
    have h₂ : ‖B.symm (Q (B v))‖ ≤ τ * ‖Q‖ * ‖(A v,B v)‖ := by
      rw [mul_assoc]
      exact (unstable _).trans (mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le (A v,B v)) (norm_nonneg _))) hu)
    have hr₀ := (mul_nonneg X.B.coe_nonneg (NNReal.coe_nonneg _)).trans hr.le
    have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    rw [split, ← add_mul] at h
    apply (mul_le_mul_of_nonneg_left h hr₀).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) cost

end ExpandingChart

/-- Strict derivative expansion of the pair of neighboring iterates
in local coordinates implies the two-sided metric criterion. -/
theorem LocalHyperbolicity.of_tangent [CompactSpace M] {g : M ≃ₜ M}
    (h : ∀ x : M, Nonempty (ExpandingChart (fun y => (g.symm y, g y)) x)) :
    Nonempty (LocalHyperbolicity g) := by
  let f (y : M) := (g.symm y, g y)
  have hf : Continuous f := g.symm.continuous.prodMk g.continuous
  have lip : LocallyLipschitz f := by
    intro x
    obtain ⟨D⟩ := h x
    obtain ⟨K,_,_,_,s,hs,hK,_⟩ := D.bounds (hf.continuousAt (x := x))
    exact ⟨K,s,hs,hK⟩
  refine LocalHyperbolicity.of_local (g := g)
    (LipschitzWith.prod_snd.locallyLipschitz.comp lip)
    (LipschitzWith.prod_fst.locallyLipschitz.comp lip) ?_
  intro x
  obtain ⟨D⟩ := h x
  obtain ⟨_,θ,hθ,ht,s,hs,_,hb⟩ := D.bounds (hf.continuousAt (x := x))
  refine ⟨θ,hθ,ht,?_⟩
  filter_upwards [prod_mem_nhds hs hs] with p hp
  exact hb _ hp.1 _ hp.2

end OneSided
