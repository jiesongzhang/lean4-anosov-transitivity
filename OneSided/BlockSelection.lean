module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Selection of a positive regular block

First make two-sided growth uniform on a set of arbitrarily large
probability. Only then select a small ball in the space of markers.
The radius can depend on the uniform growth constant. Removing measurable
null supersets lets us retain the original pointwise predicate and marker
even when their exceptional sets need not be measurable.
-/

@[expose] public section

namespace OneSided

open Function Filter MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal

variable {M Y : Type*} [MetricSpace M] {g : M ≃ₜ M}
    {b : M → ℝ} {q B : ℝ} {P : M → Prop}

/-- At an intermediate time, use the closer of the two visits to the
same block. No invariance of the block is required. -/
theorem block_middle {K : Set M} {x : M} {i n : ℕ}
    (h : ∀ y ∈ K, ∀ m : ℕ, b (g^[m] y) ≤ B * q ^ m ∧ b (g.symm^[m] y) ≤ B * q ^ m)
    (hx : x ∈ K) (hn : g^[n] x ∈ K) (hi : i ≤ n) :
    b (g^[i] x) ≤ B * q ^ min i (n - i) := by
  rcases le_total i (n - i) with he | he
  · rw [min_eq_left he]
    exact (h x hx i).1
  · rw [min_eq_right he]
    have heq : g.symm^[n-i] (g^[n] x) = g^[i] x := by
      calc
        _ = g.symm^[n-i] (g^[n-i+i] x) := by rw [Nat.sub_add_cancel hi]
        _ = _ := by
          rw [iterate_add_apply, (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate]
    exact heq ▸ (h _ hn (n-i)).2

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- Choose a two-sided exponential bound on a block of probability
above any prescribed threshold less than one. -/
theorem uniform_block (hb : Measurable b) (hq : 1 < q)
    (hreg : ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n : ℕ,
      b (g^[n] x) ≤ R * q ^ n ∧ b (g.symm^[n] x) ≤ R * q ^ n)
    (hP : ∀ᵐ x ∂μ, P x) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ K : Set M, MeasurableSet K ∧ a < μ K ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ x ∈ K, P x) ∧ ∀ x ∈ K, ∀ n : ℕ,
        b (g^[n] x) ≤ B * q ^ n ∧ b (g.symm^[n] x) ≤ B * q ^ n := by
  obtain ⟨N,hbad,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let U (m : ℕ) := {x | ∀ n : ℕ, b (g^[n] x) ≤ (1 + (m : ℝ)) * q ^ n ∧
    b (g.symm^[n] x) ≤ (1 + (m : ℝ)) * q ^ n}
  have hm (m : ℕ) : MeasurableSet (U m) := by
    unfold U
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    exact (measurableSet_le (hb.comp (g.continuous.iterate n).measurable)
      measurable_const).inter
      (measurableSet_le (hb.comp (g.symm.continuous.iterate n).measurable) measurable_const)
  have hq' := zero_lt_one.trans hq
  have mono : Monotone U := by
    intro m l hml x hx n
    have hle := mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr hml : (m : ℝ) ≤ l) 1) (pow_nonneg hq'.le n)
    exact ⟨(hx n).1.trans hle, (hx n).2.trans hle⟩
  have hmass : 1 ≤ μ (⋃ m, U m) := by
    rw [← measure_univ (μ := μ)]
    apply measure_mono_ae
    filter_upwards [hreg] with x hx _
    obtain ⟨R,hR⟩ := hx
    obtain ⟨m,hm'⟩ := exists_nat_gt R
    refine mem_iUnion.mpr ⟨m,fun n => ?_⟩
    have hle := mul_le_mul_of_nonneg_right
      (hm'.le.trans (le_add_of_nonneg_left zero_le_one)) (pow_nonneg hq'.le n)
    exact ⟨(hR n).1.trans hle, (hR n).2.trans hle⟩
  obtain ⟨m,hpos⟩ := ((tendsto_measure_iUnion_atTop mono).eventually_const_lt
    (ha.trans_le hmass)).exists
  refine ⟨U m \ N, (hm m).diff hN, by rwa [measure_sdiff_null hnull],
    1 + m, le_add_of_nonneg_right (Nat.cast_nonneg _), ?_, fun _ hx => hx.1⟩
  exact fun _ hx => by_contradiction (fun h => hx.2 (hbad h))

variable [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {φ : M → Y}

omit [MetricSpace M] [BorelSpace M] [IsProbabilityMeasure μ] in
/-- An essentially separable range suffices to make an almost-everywhere
measurable marker vary little on a positive-measure subset. -/
theorem marker_subset {U : Set M} (hU : MeasurableSet U) (hpos : 0 < μ U)
    (hφ : AEMeasurable φ μ)
    (hsep : ∃ s : Set Y, IsSeparable s ∧ ∀ᵐ x ∂μ, φ x ∈ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, K ⊆ U ∧ MeasurableSet K ∧ 0 < μ K ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ ε := by
  obtain ⟨s,⟨T,hT,hs⟩,hfull⟩ := hsep
  let : Countable T := hT.to_subtype
  obtain ⟨N,hbad,hN,hnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hφ.ae_eq_mk)
  have heq {x} (hx : x ∉ N) : φ x = hφ.mk φ x :=
    by_contradiction (fun h => hx (hbad h))
  let V (y : T) := (U \ N) ∩ hφ.mk φ ⁻¹' ball y.val (ε / 2)
  have hmass : μ U ≤ μ (⋃ i, V i) := by
    apply measure_mono_ae
    filter_upwards [hfull, compl_mem_ae_iff.mpr hnull] with x hx hgood hmem
    obtain ⟨y,hy,hclose⟩ := Metric.mem_closure_iff.mp (hs hx) (ε / 2) (by positivity)
    rw [heq hgood] at hclose
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, ⟨hmem,hgood⟩, hclose⟩
  obtain ⟨i,hi⟩ := exists_measure_pos_of_not_measure_iUnion_null (hpos.trans_le hmass).ne'
  refine ⟨V i, fun _ h => h.1.1, (hU.diff hN).inter
    (hφ.measurable_mk isOpen_ball.measurableSet), hi, ?_⟩
  intro x hx y hy
  have hx' : dist (hφ.mk φ x) i.val < ε / 2 := hx.2
  have hy' : dist (hφ.mk φ y) i.val < ε / 2 := hy.2
  rw [heq hx.1.2, heq hy.1.2]
  exact (dist_triangle_right _ _ i.val).trans (by linarith only [hx',hy'])

variable [SecondCountableTopology Y]

/-- The tolerance may be fixed after the common tempering constant. -/
theorem select_block_of_radius (hb : Measurable b) (hq : 1 < q)
    (hreg : ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n : ℕ,
      b (g^[n] x) ≤ R * q ^ n ∧ b (g.symm^[n] x) ≤ R * q ^ n)
    (hφ : AEMeasurable φ μ) (hP : ∀ᵐ x ∂μ, P x)
    {ε : ℝ → ℝ} (hε : ∀ B : ℝ, 1 ≤ B → 0 < ε B) :
    ∃ K : Set M, MeasurableSet K ∧ 0 < μ K ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ x ∈ K, P x) ∧ (∀ x ∈ K, ∀ n : ℕ,
        b (g^[n] x) ≤ B * q ^ n ∧ b (g.symm^[n] x) ≤ B * q ^ n) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ ε B := by
  obtain ⟨U,hU,hu,A,hA,hP',hbound⟩ := uniform_block hb hq hreg hP zero_lt_one
  have hsep : IsSeparable (univ : Set Y) := isSeparable_univ_iff.mpr inferInstance
  obtain ⟨K,hsub,hm,hk,hclose⟩ := marker_subset hU hu hφ
    ⟨univ,hsep,ae_of_all _ fun _ => mem_univ _⟩ (hε A hA)
  exact ⟨K,hm,hk,A,hA,fun x hx => hP' x (hsub hx),fun x hx => hbound x (hsub hx),hclose⟩

/-- Fixed tolerance version for selecting a regular return block. -/
theorem select_block (hb : Measurable b) (hq : 1 < q)
    (hreg : ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n : ℕ,
      b (g^[n] x) ≤ R * q ^ n ∧ b (g.symm^[n] x) ≤ R * q ^ n)
    (hφ : AEMeasurable φ μ) (hP : ∀ᵐ x ∂μ, P x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, MeasurableSet K ∧ 0 < μ K ∧ ∃ B : ℝ, 1 ≤ B ∧
      (∀ x ∈ K, P x) ∧ (∀ x ∈ K, ∀ n : ℕ,
        b (g^[n] x) ≤ B * q ^ n ∧ b (g.symm^[n] x) ≤ B * q ^ n) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (φ x) (φ y) ≤ ε :=
  select_block_of_radius hb hq hreg hφ hP (ε := fun _ => ε) (fun _ _ => hε)

end OneSided
