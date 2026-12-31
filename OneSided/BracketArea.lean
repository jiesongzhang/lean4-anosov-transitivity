module

public import OneSided.LocalHolonomy
public import OneSided.LocalRectangle

/-!
# A scalar area bound for the canonical bracket suffices

The hypothesis refers to a single continuous local product, at time zero.
It involves neither a density nor a choice of Jacobians. At a small
enough scale every admissible holonomy agrees with this product.
Countably many scalar area estimates yield a single majorant converging
uniformly to one on short unstable tracks.
-/

@[expose] public section

open Function Set MeasureTheory Metric
open scoped ENNReal
namespace OneSided.LocalRectangle

variable {M : Type} [MetricSpace M] [MeasurableSpace M]
  {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm} {μ : Measure M}

/-- Uniform area estimate for restrictions of the continuous local
bracket to stable disks, on the part with short unstable displacement. -/
def AreaBound (B : LocalRectangle A U) (μ : Measure M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y (s : Set M), MeasurableSet s →
    s ⊆ A.disk x B.r → (∀ z ∈ s, dist y z ≤ B.ε) →
    (∀ z ∈ s, B.meet y z ∈ U.disk z δ) →
    μ (B.meet y '' s) ≤ ENNReal.ofReal (1 + ε) * μ s

private noncomputable def error (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem error_pos (n : ℕ) : 0 < error n := by
  unfold error
  positivity

private theorem simultaneous {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ n, r ≤ d i := by
  induction n with
  | zero => exact ⟨d 0,hd 0,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]⟩
  | succ n ih =>
    obtain ⟨r,hr,hl⟩ := ih
    refine ⟨min r (d (n+1)),lt_min hr (hd _),fun i hi => ?_⟩
    rcases hi.eq_or_lt with he | h
    · rw [he]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hl i (Nat.le_of_lt_succ h))

/-- A failed displacement test at scale n+1 incurs the error at scale n.
The radii need not be decreasing. -/
private noncomputable def envelope (U : PathAtlas g.symm) (d : ℕ → ℝ) (x y : M) : ℝ≥0∞ := by
  classical
  exact ⨆ n : ℕ, if y ∈ U.disk x (d (n+1)) then 1 else ENNReal.ofReal (1 + error n)

omit [MeasurableSpace M] in
private theorem near {d : ℕ → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, y ∈ U.disk x δ →
      envelope U d x y ≤ ENNReal.ofReal (1 + ε) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt he
  obtain ⟨δ,hδ,h⟩ := simultaneous hd N
  refine ⟨δ,hδ,fun x y hy => iSup_le fun n => ?_⟩
  split
  · exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right he.le))
  · rename_i hfail
    have hn : N ≤ n := le_of_not_gt (fun hn => hfail (U.disk_mono _ (h _ hn) hy))
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add_right
    exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < N + 1)
      (add_le_add_left (Nat.cast_le.mpr hn) (1 : ℝ))).trans hN.le

variable [CompactSpace M] [BorelSpace M]

private theorem bound_integral {d : ℕ → ℝ} (hd : ∀ n, d n ≤ error n)
    {F : M → M} (hF : Measurable F) {s : Set M} (hs : MeasurableSet s)
    (h0 : ∀ z ∈ s, F z ∈ U.disk z (d 0))
    (h : ∀ n (v : Set M), MeasurableSet v → v ⊆ s →
      (∀ z ∈ v, F z ∈ U.disk z (d n)) →
      μ (F '' v) ≤ ENNReal.ofReal (1 + error n) * μ v) :
    μ (F '' s) ≤ ∫⁻ z in s, envelope U d z (F z) ∂μ := by
  classical
  let E (n : ℕ) := {z | F z ∈ U.disk z (d n)}
  let V : ℕ → Set M
    | 0 => s ∩ {z | F z = z}
    | n+1 => s ∩ (E n \ E (n+1))
  have hV : (⋃ i, V i) = s := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨_|i,hz⟩ <;> exact hz.1
    intro hz
    by_cases he : F z = z
    · exact ⟨0,hz,he⟩
    by_contra hn
    have hall (i : ℕ) : z ∈ E i := by
      induction i with
      | zero => exact h0 _ hz
      | succ i ih => exact of_not_not fun hh => hn ⟨i+1,hz,ih,hh⟩
    obtain ⟨n,hlt⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
    exact (mem_ball.mp (U.disk_subset_ball _ _ (hall n))).not_ge (hlt.le.trans' (hd n))
  have hm (i) : MeasurableSet (E i) := U.measurable_tracks hF _
  have hmV (i) : MeasurableSet (V i) := by
    cases i with
    | zero => exact hs.inter (measurableSet_eq_fun hF measurable_id)
    | succ i => exact hs.inter ((hm i).diff (hm _))
  let W := disjointed V
  have hw : (⋃ i, W i) = s := iUnion_disjointed.trans hV
  have hmW : ∀ i, MeasurableSet (W i) := MeasurableSet.disjointed hmV
  have hb (i : ℕ) : μ (F '' W i) ≤ ∫⁻ z in W i, envelope U d z (F z) ∂μ := by
    have hi : W i ⊆ V i := disjointed_subset V i
    cases i with
    | zero =>
      rw [image_congr (show ∀ z ∈ W 0, F z = id z from fun _ hz => (hi hz).2),image_id,
        ← one_mul (μ (W 0)),← setLIntegral_const]
      apply setLIntegral_mono' (hmW 0)
      intro z _
      apply le_iSup_of_le 0
      split
      · exact le_rfl
      exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (error_pos _).le))
    | succ n =>
      refine (h n _ (hmW _) (fun _ hz => (hi hz).1) (fun _ hz => (hi hz).2.1)).trans ?_
      rw [← setLIntegral_const]
      apply setLIntegral_mono' (hmW _)
      intro z hz
      apply le_iSup_of_le n
      rw [ite_eq_right (show F z ∉ U.disk z (d (n+1)) from (hi hz).2.2)]
  rw [← hw,image_iUnion,lintegral_iUnion hmW (disjoint_disjointed V)]
  exact (measure_iUnion_le _).trans (tsum_le_tsum hb)

/-- One scalar estimate on a single canonical bracket yields the
time-zero bounds for every local holonomy. -/
theorem AreaBound.exists_localHolonomy {B : LocalRectangle A U}
    (h : B.AreaBound μ) : Nonempty (LocalHolonomy A U μ) := by
  constructor
  choose δ hδ hc using fun n => h (error n) (error_pos n)
  let d (n : ℕ) := min (δ n) (error n)
  have hd (n) : 0 < d n := lt_min (hδ n) (error_pos n)
  let ρ := min (d 0) (min B.r (B.ε/2))
  have hρ : 0 < ρ := lt_min (hd 0) (lt_min B.r_pos (half_pos B.pos))
  have hr : ρ ≤ B.r := (min_le_right _ _).trans (min_le_left _ _)
  have he : ρ ≤ B.ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hρ,envelope U d,fun _ he => near hd he,?_⟩
  intro x y s F hs hF hx hy _ hu
  have hb (z) (hz : z ∈ s) : dist y z ≤ B.ε := by
    have h₁ := mem_ball.mp (A.disk_subset_ball _ _ (hy hz))
    have h₂ := mem_ball.mp (U.disk_subset_ball _ _ (hu z hz))
    linarith [dist_triangle_left y z (F z)]
  have eq (z) (hz : z ∈ s) : B.meet y z = F z :=
    B.eq_of_reach (hb z hz)
      ((A.reach_iff _ _ _).mpr ⟨(hy hz).1,(hy hz).2.le.trans hr⟩)
      ((U.reach_iff _ _ _).mpr ⟨(hu z hz).1,(hu z hz).2.le.trans hr⟩)
  refine bound_integral (U := U) (d := d) (fun _ => min_le_right _ _) hF hs
    (fun z hz => U.disk_mono _ (min_le_left _ _) (hu z hz)) ?_
  intro n v hv hvs ht
  rw [← image_congr (fun z hz => eq z (hvs hz))]
  apply hc n x y v hv (hvs.trans (hx.trans (A.disk_mono x hr))) (fun z hz => hb z (hvs hz))
  intro z hz
  rw [eq z (hvs hz)]
  exact U.disk_mono _ (min_le_left _ _) (ht z hz)

noncomputable def AreaBound.localHolonomy {B : LocalRectangle A U}
    (h : B.AreaBound μ) : LocalHolonomy A U μ :=
  Classical.choice h.exists_localHolonomy

end OneSided.LocalRectangle
