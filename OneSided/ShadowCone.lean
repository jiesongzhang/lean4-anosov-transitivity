module

public import OneSided.Adapted
public import OneSided.Comparison
public import OneSided.RegularReturns

/-!
# Transporting an adapted cone to a periodic orbit

The regular orbit carries the fast and slow heights. A different isometry
can be used at each step to compare the shadowing orbit to it. The first
and last isometries coincide because the reference orbit returns to the
same label, and the shadowing orbit is periodic.
-/

@[expose] public section
open MeasureTheory Function Filter
namespace OneSided

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M ≃ₜ M} {C : Cocycle (⇑g) E}

theorem Cocycle.HolderFrames.small_scale (H : C.HolderFrames) {q B ζ : ℝ}
    (hq : 1 < q) (hB : 1 ≤ B) (hz : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ η < H.δ ∧ B * q * H.L * η ^ H.α ≤ ζ := by
  have hK := mul_pos (mul_pos (zero_lt_one.trans_le hB) (zero_lt_one.trans hq)) H.hL
  have hw := div_pos hz hK
  obtain ⟨η,hη,hlt⟩ := exists_between (lt_min H.hδ (Real.rpow_pos_of_pos hw H.α⁻¹))
  obtain ⟨hd,he⟩ := lt_min_iff.mp hlt
  refine ⟨η,hη,hd,?_⟩
  have hu := Real.rpow_le_rpow hη.le he.le H.hα.le
  rw [Real.rpow_inv_rpow hw.le H.hα.ne'] at hu
  exact (le_div_iff₀' hK).mp hu

namespace RateSplit

variable [FiniteDimensional ℝ E] [MeasurableSpace M]
  {D : LinearData g (E →L[ℝ] E)} {μ : Measure M} (R : RateSplit D μ)

/-- A return in one comparison chart suffices. Only the shadowing point
has to be periodic. -/
theorem shadow_chain (H : C.HolderFrames) (hD : ∀ x Z, D.F x Z = Ad (C.step x) Z)
    {q τ B η ζ ε t : ℝ} (hq : 1 < q) (hqτ : q * τ ^ H.α ≤ 1) (hτ : 0 ≤ τ)
    (hB : 1 ≤ B) (hη : 0 < η) (hηδ : η < H.δ) (hz : 0 < ζ)
    (hζ : B * q * H.L * η ^ H.α ≤ ζ) (ha : 1 < R.r - 2 * ζ) (ht : 0 ≤ t)
    (hc : R.s + 2 * ζ ≤ t * (R.r - 2 * ζ)) (he : 0 ≤ ε) (hsmall : 4 * ε < 1 - t)
    {x p : M} {n : ℕ} (hn : 0 < n) (hn' : 2 * B < (R.r - 2 * ζ) ^ n)
    (hgood : ∀ i : ℕ, R.Good (g^[i] x))
    (hb : ∀ i ≤ n, R.b (g^[i] x) ≤ B * q ^ min i (n-i))
    (hlabel : H.label x = H.label (g^[n] x))
    (hclose : ∀ Z, |R.u x Z - R.u (g^[n] x) Z| ≤ ε * ‖Z‖ ∧
      |R.v x Z - R.v (g^[n] x) Z| ≤ ε * ‖Z‖)
    (hp : IsPeriodicPt g n p)
    (htrack : ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ η * τ ^ min i (n-i)) :
    ConeChain g C.step p n := by
  let J (i : ℕ) := H.I (H.label (g^[i] x)) (g^[i] p)
  have hJ : J n = J 0 := by
    simp only [J, ← hlabel, show g^[n] p = p from hp, iterate_zero_apply]
  let U (i : ℕ) (Z : E →L[ℝ] E) := R.u (g^[i] x) (J i Z)
  let V (i : ℕ) (Z : E →L[ℝ] E) := R.v (g^[i] x) (J i Z)
  have dom (i : ℕ) (Z : E →L[ℝ] E) : ‖Z‖ ≤ U i Z + V i Z := by
    simpa only [(J i).norm_map] using (hgood i).dominates (J i Z)
  refine ConeChain.of_estimates U V hn ha hc ht (zero_lt_one.trans_le hB) hn' he hsmall
    ?_ (dom 0) (dom n) ?_ ?_ ?_ ?_
  · obtain ⟨w,hw⟩ := (hgood 0).start
    exact ⟨(J 0).symm w, by simpa only [U,V,LinearIsometryEquiv.apply_symm_apply] using hw⟩
  · intro Z
    have hbn : R.b (g^[n] x) ≤ B := by simpa using hb n le_rfl
    have hu := R.u_le (g^[n] x) (J n Z)
    rw [(J n).norm_map] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hbn (norm_nonneg Z))
  · intro Z
    simpa only [U, hJ, iterate_zero_apply, (J 0).norm_map] using (hclose (J 0 Z)).1
  · intro Z
    simpa only [V, hJ, iterate_zero_apply, (J 0).norm_map] using (hclose (J 0 Z)).2
  intro i hi Z _ hcone
  have hsize : ‖Z‖ ≤ 2 * U i Z := by linarith only [dom i Z, hcone]
  let Y := J (i+1) (Ad (C.step (g^[i] p)) Z)
  let W := D.F (g^[i] x) (J i Z)
  have hterm : R.b (g^[i+1] x) * ‖Y - W‖ ≤ ζ * ‖Z‖ := by
    have h := H.shadow_bound hq hqτ hτ hB hη hηδ hi (zero_le_one.trans (R.b_one _))
      (hb (i+1) hi) (htrack i hi.le) Z
    apply le_trans _ (mul_le_mul_of_nonneg_right hζ (norm_nonneg Z))
    simpa only [Y, W, J, iterate_succ_apply', hD] using h
  have hdist := R.perturb (g^[i+1] x) Y W
  have hu : R.r * U i Z ≤ R.u (g^[i+1] x) W := by
    rw [iterate_succ_apply']
    exact (hgood i).grows (J i Z)
  have hv : R.v (g^[i+1] x) W ≤ R.s * U i Z := by
    rw [iterate_succ_apply']
    exact ((hgood i).upper (J i Z)).trans (mul_le_mul_of_nonneg_left hcone R.slow.le)
  have err := mul_le_mul_of_nonneg_left hsize hz.le
  constructor
  · change (R.r - 2 * ζ) * U i Z ≤ R.u (g^[i+1] x) Y
    linarith only [hu,err,(abs_le.mp (hdist.1.trans hterm)).1]
  · change R.v (g^[i+1] x) Y ≤ (R.s + 2 * ζ) * U i Z
    linarith only [hv,err,(abs_le.mp (hdist.2.trans hterm)).2]

variable [BorelSpace M] [IsProbabilityMeasure μ] [CompactSpace M]

include R in
/-- A measurable splitting with a fast expanding band gives a periodic
cone witness. First make the heights close on a common block, then select
a tracking tolerance and wait for a sufficiently long return. -/
theorem periodic_witness (H : C.HolderFrames) (hD : ∀ x Z, D.F x Z = Ad (C.step x) Z)
    (hg : MeasurePreserving g μ μ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (closing : ExponentialClosing g τ) :
    ∃ p n, 0 < n ∧ IsPeriodicPt g n p ∧ ConeChain g C.step p n := by
  let q := 2 - τ ^ H.α
  have hq : 1 < q := by
    unfold q
    linarith only [Real.rpow_lt_one hτ hτ' H.hα]
  have hqτ : q * τ ^ H.α ≤ 1 := by
    unfold q
    linarith only [sq_nonneg (1 - τ ^ H.α)]
  let ζ := min ((R.r - 1) / 4) ((R.r - R.s) / 8)
  have hz : 0 < ζ := lt_min (div_pos (sub_pos.mpr R.fast) (by norm_num))
    (div_pos (sub_pos.mpr R.gap) (by norm_num))
  have hz₁ : ζ ≤ (R.r - 1) / 4 := min_le_left _ _
  have hz₂ : ζ ≤ (R.r - R.s) / 8 := min_le_right _ _
  have ha : 1 < R.r - 2 * ζ := by linarith only [R.fast, hz₁]
  have ha' := zero_lt_one.trans ha
  let t := (R.s + 2 * ζ) / (R.r - 2 * ζ)
  have ht : 0 ≤ t := div_nonneg (by linarith only [R.slow, hz]) ha'.le
  have ht' : t < 1 := (div_lt_iff₀ ha').mpr (by linarith only [R.gap, hz₂])
  have hc : R.s + 2 * ζ ≤ t * (R.r - 2 * ζ) := (div_mul_cancel₀ _ ha'.ne').symm.le
  let ε := (1 - t) / 8
  have he : 0 < ε := div_pos (sub_pos.mpr ht') (by norm_num)
  have he' : ε < 1 := by unfold ε; linarith only [ht]
  have hsmall : 4 * ε < 1 - t := by unfold ε; linarith only [ht']
  have hlabel : Measurable H.label := H.measurable.mono OpensMeasurableSpace.borel_le le_rfl
  obtain ⟨K, hm, hK, B, hB, hgood, hb, hnear⟩ := R.block hg H.label hlabel hq he he'
  obtain ⟨η, hη, hηδ, hζ⟩ := H.small_scale hq hB hz
  obtain ⟨δ, hδ, hclose⟩ := closing η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (eventually_gt_atTop (2 * B)))
  obtain ⟨x, hx, n, hn, hNn, hnx, hdist⟩ := near_return hg hm hK.ne' N hδ
  obtain ⟨p, hp, htrack⟩ := hclose n hn x hdist
  obtain ⟨hl, hprofiles⟩ := hnear x hx _ hnx
  exact ⟨p, n, hn, hp, R.shadow_chain H hD hq hqτ hτ hB hη hηδ hz hζ ha ht hc he.le
    hsmall hn (hN n hNn) (hgood x hx) (hb x hx n hnx) hl hprofiles hp htrack⟩

end RateSplit
end OneSided
