module

public import OneSided.LeafLength
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# The intrinsic distance is the minimum ambient length

For a path in a leaf we measure length by Mathlib's metric total
variation of the ambient projection. Parametrization by cumulative
variation respects leaf continuity because the projection is injective
and the map onto the parameter range is a quotient map. This includes
curves with constant subarcs and paths of length zero.
-/

@[expose] public section

open Set Function Metric Topology unitInterval
namespace OneSided

private theorem interval_full : Icc (0 : I) 1 = univ :=
  eq_univ_of_forall fun t => t.property

/-- Parametrize by ambient variation, keeping continuity in the source
topology even if the injection is not a topological embedding. -/
theorem reparametrize_by_variation {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (ι : X → Y) (hι : Continuous ι) (inj : Injective ι)
    (c : I → X) (hc : Continuous c) (hv : BoundedVariationOn (ι ∘ c) univ) :
    ∃ d : I → X, Continuous d ∧ d 0 = c 0 ∧ d 1 = c 1 ∧
      ∀ s t, dist (ι (d s)) (ι (d t)) ≤ (eVariationOn (ι ∘ c) univ).toReal * dist s t := by
  let V := variationOnFromTo (ι ∘ c) univ 0
  have hV : Continuous V := continuous_iff_continuousAt.mpr fun t =>
    (hv.continuousAt_variationOnFromTo_iff 0 t).mpr (hι.comp hc).continuousAt
  have hz : V 0 = 0 := variationOnFromTo.self _ _ _
  have he : V 1 = (eVariationOn (ι ∘ c) univ).toReal := by
    rw [show V 1 = _ from variationOnFromTo.eq_of_le (ι ∘ c) univ
      (show (0 : I) ≤ 1 from zero_le_one), interval_full, univ_inter]
  have hp : 0 ≤ V 1 := he.symm ▸ ENNReal.toReal_nonneg
  have hdist (s t : I) : dist (ι (c s)) (ι (c t)) ≤ dist (V s) (V t) := by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm (V s)]
      exact this t s (le_of_not_ge hst)
    rw [dist_comm (V s), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn (mem_univ (0 : I))
        (mem_univ s) (mem_univ t) hst))]
    rw [variationOnFromTo.sub_right hv.locallyBoundedVariationOn (mem_univ _) (mem_univ _)
      (mem_univ _), variationOnFromTo.eq_of_le _ _ hst]
    exact (hv.mono inter_subset_left).dist_le ⟨mem_univ _,le_rfl,hst⟩ ⟨mem_univ _,hst,le_rfl⟩
  have hq : IsQuotientMap (rangeFactorization V) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hV.rangeFactorization
  choose r hr using hq.surjective
  have hcr : (c ∘ r) ∘ rangeFactorization V = c := by
    funext t
    apply inj
    apply dist_le_zero.mp
    have hrt : V (r (rangeFactorization V t)) = V t := congrArg Subtype.val (hr _)
    exact (hdist _ _).trans_eq (by rw [hrt,dist_self])
  have hcont : Continuous (c ∘ r) := hq.continuous_iff.mpr (hcr.symm ▸ hc)
  have hrange (t : I) : V 1 * (t : ℝ) ∈ range V :=
    intermediate_value_univ 0 1 hV
      ⟨hz.le.trans (mul_nonneg hp t.2.1), mul_le_of_le_one_right hp t.2.2⟩
  let u : I → range V := fun t => ⟨V 1 * (t : ℝ), hrange t⟩
  have hu : Continuous u :=
    (continuous_const.mul continuous_subtype_val).subtype_mk hrange
  refine ⟨(c ∘ r) ∘ u, hcont.comp hu, ?_, ?_, ?_⟩
  · have h0 : u 0 = rangeFactorization V 0 := Subtype.ext (by simp [u, hz])
    rw [comp_apply, h0]
    exact congrFun hcr 0
  · have h1 : u 1 = rangeFactorization V 1 := Subtype.ext (by simp [u])
    rw [comp_apply, h1]
    exact congrFun hcr 1
  · intro s t
    have hru (a : I) : V (r (u a)) = V 1 * (a : ℝ) := congrArg Subtype.val (hr _)
    apply (hdist (r (u s)) (r (u t))).trans_eq
    rw [hru, hru, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hp, he,
      Subtype.dist_eq, Real.dist_eq]

namespace OrbitLeaf

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {x : M}

/-- Every leaf-continuous path has ambient length at least its intrinsic endpoint distance. -/
theorem edist_le_variation (c : I → OrbitLeaf A x) (hc : Continuous c) :
    edist (c 0) (c 1) ≤ eVariationOn (fun t => (c t).pt) univ := by
  change edist (c 0) (c 1) ≤ eVariationOn (pt ∘ c) univ
  by_cases h : eVariationOn (pt ∘ c) univ = ⊤
  · exact le_top.trans_eq h.symm
  obtain ⟨d,hd,h0,h1,hL⟩ := reparametrize_by_variation pt continuous_pt
    (fun _ _ h => OrbitLeaf.ext h) c hc h
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal h, ← h0, ← h1]
  exact dist_le_of_ambient_path d hd hL

/-- The endpoint estimate also holds on each closed subinterval. -/
theorem edist_le_variation_Icc (c : I → OrbitLeaf A x) (hc : Continuous c)
    {a b : I} (hab : a ≤ b) :
    edist (c a) (c b) ≤ eVariationOn (pt ∘ c) (Icc a b) := by
  have hm : MonotoneOn (Icc.convexComb a b) univ := by
    intro s _ t _ hst
    change (Icc.convexComb a b s : ℝ) ≤ (Icc.convexComb a b t : ℝ)
    simp only [Icc.coe_convexComb]
    linarith only [mul_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))
      (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))]
  have hr : MapsTo (Icc.convexComb a b) univ (Icc a b) :=
    fun u _ => ⟨Icc.le_convexComb hab u, Icc.convexComb_le hab u⟩
  apply le_trans _ (eVariationOn.comp_le_of_monotoneOn (pt ∘ c) _ hm hr)
  simpa only [comp_apply, Icc.convexComb_zero, Icc.convexComb_one] using!
    edist_le_variation (c ∘ Icc.convexComb a b) (hc.comp (Icc.continuous_convexComb a b))

/-- Projection preserves the length of every continuous curve, including
those of infinite variation. -/
theorem variation_eq_ambient (c : I → OrbitLeaf A x) (hc : Continuous c) :
    eVariationOn c univ = eVariationOn (fun t => (c t).pt) univ := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n,u,hu,_⟩
    calc
      _ ≤ ∑ i ∈ Finset.range n, eVariationOn (pt ∘ c) (Icc (u i) (u (i+1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [edist_comm]
        exact edist_le_variation_Icc c hc (hu (Nat.le_succ i))
      _ = eVariationOn (pt ∘ c) (Icc (u 0) (u n)) := eVariationOn.sum' _ hu
      _ ≤ eVariationOn (pt ∘ c) univ := eVariationOn.mono _ (subset_univ _)
  · have h : LipschitzWith 1 (pt : OrbitLeaf A x → M) :=
      LipschitzWith.of_dist_le_mul fun p q => by simpa using p.ambient_le q
    simpa only [ENNReal.coe_one, one_mul] using!
      h.lipschitzOnWith.comp_eVariationOn_le (show MapsTo c univ univ from mapsTo_univ _ _)

private theorem unit_variation : eVariationOn (id : I → I) univ = 1 := by
  have hm : MonotoneOn (fun t : I => (t : ℝ)) univ := fun _ _ _ _ h => h
  have h := hm.eVariationOn_eq (mem_univ 0) (mem_univ 1)
  rw [interval_full, univ_inter] at h
  change eVariationOn (fun t : I => (t : ℝ)) univ = 1
  simpa using h

/-- The infimum over lengths of continuous paths in a leaf is attained. -/
theorem least_ambient_variation (p q : OrbitLeaf A x) :
    IsLeast {v | ∃ c : I → OrbitLeaf A x, Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      eVariationOn (fun t => (c t).pt) univ = v} (edist p q) := by
  constructor
  · obtain ⟨c,hc,hp,hq,hL⟩ := (p.least_ambient_speed q).1
    refine ⟨c,hc,hp,hq,le_antisymm ?_ ?_⟩
    · have hl : LipschitzWith (nndist p q) (pt ∘ c) :=
        LipschitzWith.of_dist_le_mul fun s t => (hL s t).trans_eq (by rw [dist_nndist p q])
      have hbound := hl.lipschitzOnWith.comp_eVariationOn_le
        (show MapsTo (id : I → I) univ univ from mapsTo_univ _ _)
      rw [unit_variation, mul_one, ← edist_nndist] at hbound
      exact hbound
    · simpa only [hp,hq] using edist_le_variation c hc
  · rintro _ ⟨c,hc,rfl,rfl,rfl⟩
    exact edist_le_variation c hc

theorem edist_eq_sInf_variation (p q : OrbitLeaf A x) :
    edist p q = sInf {v | ∃ c : I → OrbitLeaf A x, Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      eVariationOn (fun t => (c t).pt) univ = v} :=
  (p.least_ambient_variation q).csInf_eq.symm

end OrbitLeaf
end OneSided
