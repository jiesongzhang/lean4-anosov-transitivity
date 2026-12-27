module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A diameter estimate at the critical exponent

A finite partition of the source cutoff into inverse branches supplies the
local input. We use the change of variables formula on each piece and a local
minimum argument at active branches to bound the total target energy. We
derive the global Lipschitz bound on minimizing segments.

Volume doubling and the weak Poincaré inequality yield a bound on differences
of means. The two dyadic chains start with the same ball of radius `2 * ρ`.
After the first step their centers can differ. Summing the resulting local
energy costs on disjoint balls yields the diameter estimate.

All target distances are intrinsic. For a smooth application the caller must
supply a cutoff and its chart data, the one-piece change of variables and
chain estimates, and the metric and Poincaré hypotheses on the leaf. No
global injectivity or bound on the number of branches enters the estimate.
-/

@[expose] public section

namespace OneSided

open MeasureTheory Set Metric
open scoped ENNReal Topology unitInterval

variable {Y : Type*} {S T : Set Y}
variable {d : ℕ} {A B C K L ρ R : ℝ}

/-- The factor from the smallest singular value is exactly one. This is why the
distortion exponent is one less than the dimension. -/
theorem jacobian_cost {m : ℝ} {sing : Fin d → ℝ}
    (hm : 0 ≤ m) (hsing : ∀ i, 0 ≤ sing i) (hK : ∀ i, m * sing i ≤ K)
    (hmin : ∃ i, m * sing i = 1) : m^d * (∏ i, sing i) ≤ K^(d-1) := by
  obtain ⟨j, hj⟩ := hmin
  let s := (Finset.univ : Finset (Fin d)).erase j
  have hcard : s.card = d-1 := by
    simp [s, Finset.card_erase_of_mem]
  calc
    m^d * (∏ i, sing i) = ∏ i, m * sing i := by
      rw [Finset.prod_mul_distrib]; simp
    _ = ∏ i ∈ s, m * sing i :=
      (Finset.prod_erase Finset.univ (f := fun i => m * sing i) hj).symm
    _ ≤ ∏ _i ∈ s, K := Finset.prod_le_prod₀ (fun i _ => mul_nonneg hm (hsing i))
      (fun i _ => hK i)
    _ = K^(d-1) := by rw [Finset.prod_const, hcard]

/-- Local branch data on a measurable piece of a source chart. The map is
restricted to that piece but its inverse-branch cutoff extends to a neighborhood
of each point of the image. The source pieces can be taken disjoint even though
their target images overlap. -/
structure EnergyPiece (Y : Type*) (d : ℕ) where
  source : Set (Fin d → ℝ)
  volume : Measure source
  map : source → Y
  branch : Y → ℝ
  gradient : source → ℝ
  inverseNorm : source → ℝ
  singular : source → Fin d → ℝ

/-- Target derivative in coordinates centered at the point of evaluation. -/
noncomputable def chartSlope (chart : Y → (Fin d → ℝ) → Y) (v : Y → ℝ) (y : Y) :=
  ‖fderiv ℝ (v ∘ chart y) 0‖

namespace EnergyPiece

variable (P : EnergyPiece Y d) (chart : Y → (Fin d → ℝ) → Y)

noncomputable def sourceEnergy : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((P.gradient x)^d) ∂P.volume

noncomputable def cost : Y → ℝ≥0∞ :=
  (range P.map).indicator (fun y => ENNReal.ofReal ((chartSlope chart P.branch y)^d))

/-- The chart inputs for one branch. The change of variables is used only on
this individual injective piece. The chain bound allows a constant for the
choice of coordinate norms, absorbed into the source gradient bound. -/
structure Conditions [MeasurableSpace Y] (ν : Measure Y) (v : Y → ℝ) (K : ℝ) : Prop where
  smooth : ∀ x, DifferentiableAt ℝ (P.branch ∘ chart (P.map x)) 0
  below : ∀ x, ∀ᶠ u in 𝓝 0, P.branch (chart (P.map x) u) ≤ v (chart (P.map x) u)
  chain : ∀ x, chartSlope chart P.branch (P.map x) ≤ P.gradient x * P.inverseNorm x
  nonneg : ∀ x, 0 ≤ P.gradient x ∧ 0 ≤ P.inverseNorm x ∧ ∀ i, 0 ≤ P.singular x i
  distortion : ∀ x i, P.inverseNorm x * P.singular x i ≤ K
  minimum : ∀ x, ∃ i, P.inverseNorm x * P.singular x i = 1
  measurable : AEMeasurable (P.cost chart) ν
  change : (∫⁻ y, P.cost chart y ∂ν) =
    ∫⁻ x, ENNReal.ofReal ((chartSlope chart P.branch (P.map x))^d *
      (∏ i, P.singular x i)) ∂P.volume

variable {P chart} [MeasurableSpace Y] {ν : Measure Y} {v : Y → ℝ}

/-- At a point of contact with a differentiable branch, the derivative of
the cutoff coincides with that of this branch whenever the former exists.
At a nondifferentiability point Lean assigns a zero total derivative. -/
theorem Conditions.contact (h : P.Conditions chart ν v K)
    (hc : ∀ y, chart y 0 = y) (x : P.source) (heq : P.branch (P.map x) = v (P.map x)) :
    chartSlope chart v (P.map x) ≤ chartSlope chart P.branch (P.map x) := by
  have hmin : IsLocalMin ((v ∘ chart (P.map x)) - (P.branch ∘ chart (P.map x))) 0 := by
    filter_upwards [h.below x] with u hu
    simp only [Pi.sub_apply, Function.comp_apply, hc, heq, sub_self]
    exact sub_nonneg.mpr hu
  unfold chartSlope
  by_cases hv : DifferentiableAt ℝ (v ∘ chart (P.map x)) 0
  · have he := hmin.fderiv_eq_zero
    rw [fderiv_sub hv (h.smooth x)] at he
    rw [sub_eq_zero.mp he]
  · rw [fderiv_zero_of_not_differentiableAt hv, norm_zero]
    exact norm_nonneg _

theorem Conditions.integral (h : P.Conditions chart ν v K) (hk : 0 ≤ K) :
    (∫⁻ y, P.cost chart y ∂ν) ≤ ENNReal.ofReal (K^(d-1)) * P.sourceEnergy := by
  rw [h.change, sourceEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  obtain ⟨hg,hm,hsing⟩ := h.nonneg x
  dsimp only
  rw [← ENNReal.ofReal_mul (pow_nonneg hk _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (chartSlope chart P.branch (P.map x))^d * (∏ i, P.singular x i)
        ≤ (P.gradient x * P.inverseNorm x)^d * (∏ i, P.singular x i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.chain x) d)
        (Finset.prod_nonneg fun i _ => hsing i)
    _ = (P.inverseNorm x^d * (∏ i, P.singular x i)) * P.gradient x^d := by
      rw [mul_pow]; ring
    _ ≤ K^(d-1) * P.gradient x^d := mul_le_mul_of_nonneg_right
      (jacobian_cost hm hsing (h.distortion x) (h.minimum x)) (pow_nonneg hg _)

end EnergyPiece

/-- Radius and source volume enter with opposite powers in dimension `d`. -/
def SourceControl {n : ℕ} (P : Fin n → EnergyPiece Y d) (B : ℝ) : Prop :=
  ∃ (r G W : ℝ), 0 < r ∧ 0 ≤ G ∧ 0 ≤ W ∧ G^d * W ≤ B ∧
    (∀ i x, 0 ≤ (P i).gradient x ∧ (P i).gradient x ≤ G / r) ∧
    (∑ i, (P i).volume univ) ≤ ENNReal.ofReal (W * r^d)

/-- Sum over the source partition only once. No target multiplicity occurs. -/
theorem SourceControl.budget {n : ℕ} {P : Fin n → EnergyPiece Y d}
    (h : SourceControl P B) : (∑ i, (P i).sourceEnergy) ≤ ENNReal.ofReal B := by
  obtain ⟨r,G,W,hr,hG,_,hB,hg,hvol⟩ := h
  have hi (i : Fin n) :
      (P i).sourceEnergy ≤ ENNReal.ofReal ((G / r)^d) * (P i).volume univ := by
    rw [EnergyPiece.sourceEnergy, ← lintegral_const]
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg i x).1 (hg i x).2 d)
  calc
    _ ≤ ∑ i, ENNReal.ofReal ((G / r)^d) * (P i).volume univ :=
      Finset.sum_le_sum fun i _ => hi i
    _ ≤ ENNReal.ofReal ((G / r)^d) * ENNReal.ofReal (W * r^d) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right hvol _
    _ ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_mul (by positivity), div_pow, mul_comm W, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
      exact ENNReal.ofReal_le_ofReal hB

variable [MetricSpace Y]

/-- A minimizing segment parametrized on the unit interval. -/
def HasSegments (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ p q : Y, ∃ γ : I → Y, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
    ∀ a b : I, a ≤ b → dist (γ a) (γ b) ≤ dist p q * (b.val - a.val)

/-- A finite subdivision of a minimizing segment upgrades one-sided local
difference estimates without changing the Lipschitz constant. -/
theorem HasSegments.global_bound {v : Y → ℝ} (h : HasSegments Y) (hL : 0 ≤ L)
    (hloc : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, v p - v q ≤ L * dist p q) (p q : Y) :
    v p - v q ≤ L * dist p q := by
  obtain ⟨γ,hγ,hp,hq,hspd⟩ := h p q
  choose U hU hmem hbound using hloc
  obtain ⟨t,h₀,hmono,⟨N,hN⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun x => γ ⁻¹' U x)
      (fun x => (hU x).preimage hγ)
      (fun a _ => mem_iUnion.mpr ⟨γ a,hmem _⟩)
  have hsum (n : ℕ) : v p - v (γ (t n)) ≤ L * dist p q * (t n).val := by
    induction n with
    | zero => simp [h₀, hp]
    | succ n ih =>
      obtain ⟨x,hx⟩ := hsub n
      have ht := hmono (Nat.le_succ n)
      have hstep := hbound x (γ (t n)) (hx (left_mem_Icc.mpr ht))
        (γ (t (n+1))) (hx (right_mem_Icc.mpr ht))
      have hlen := mul_le_mul_of_nonneg_left (hspd _ _ ht) hL
      linarith
  simpa [hN N le_rfl, hq] using hsum N

/-- Each inverse branch extends past the closure of its assigned piece.
The comparison with the cutoff continues to hold on this extension. -/
def EnergyPiece.LocalControl (P : EnergyPiece Y d) (v : Y → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ closure (range P.map), ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
    (∀ p ∈ U, P.branch p ≤ v p) ∧
    (∀ p ∈ U, ∀ q ∈ U, P.branch p - P.branch q ≤ 4 * L * dist p q)

/-- The maximum of the transported source cutoff is attained on some branch
wherever positive. The chart formula specifies its energy measure. The
source energy is summed over the pieces before applying the uniform bound. -/
structure CutoffTransport [MeasurableSpace Y] (d : ℕ) (B K L : ℝ)
    (v : Y → ℝ) (ν μ : Measure Y) : Prop where
  dimension : 0 < d
  budget : 0 ≤ B
  nonneg : ∀ y, 0 ≤ v y
  pieces : ∃ (chart : Y → (Fin d → ℝ) → Y) (n : ℕ) (P : Fin n → EnergyPiece Y d),
    (∀ y, chart y 0 = y) ∧
    (∀ s, MeasurableSet s → μ s = ∫⁻ y in s, ENNReal.ofReal ((chartSlope chart v y)^d) ∂ν) ∧
    (∀ i, (P i).Conditions chart ν v K) ∧
    (∀ i, (P i).LocalControl v L) ∧
    (∀ y, 0 < v y → ∃ (i : Fin n) (x : (P i).source),
      (P i).map x = y ∧ (P i).branch y = v y) ∧
    SourceControl P B

/-- Around each point, shrink the common neighborhood so that branches not
meeting its closure cannot be active. Use only a branch maximizing at the first
endpoint of each segment. -/
theorem CutoffTransport.lip [MeasurableSpace Y] {v : Y → ℝ} {ν μ : Measure Y}
    (h : CutoffTransport d B K L v ν μ) (hs : HasSegments Y) (hL : 0 ≤ L) :
    ∀ p q : Y, v p - v q ≤ 4 * L * dist p q := by
  obtain ⟨_,n,P,_,_,_,hbranches,hat,_⟩ := h.pieces
  apply hs.global_bound (by positivity)
  intro x
  have hex (i : Fin n) : ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, p ∈ range (P i).map → ∀ q ∈ U,
        (P i).branch p - v q ≤ 4 * L * dist p q := by
    by_cases hx : x ∈ closure (range (P i).map)
    · obtain ⟨U,ho,hxU,hb,hl⟩ := hbranches i x hx
      exact ⟨U,ho,hxU, fun p hp _ q hq =>
        (sub_le_sub_left (hb q hq) _).trans (hl p hp q hq)⟩
    · exact ⟨(closure (range (P i).map))ᶜ,isClosed_closure.isOpen_compl,hx,
        fun _ hp hpr => (hp (subset_closure hpr)).elim⟩
  choose U hU hm hloc using hex
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, mem_iInter.mpr hm, ?_⟩
  intro p hp q hq
  rcases (h.nonneg p).eq_or_lt with he | hpos
  · rw [← he]
    exact (sub_nonpos.mpr (h.nonneg q)).trans (by positivity)
  obtain ⟨i,z,hz,he⟩ := hat p hpos
  rw [← he]
  exact hloc i p (mem_iInter.mp hp i) ⟨z,hz⟩ q (mem_iInter.mp hq i)

/-- The maximum over inverse branches pays for only one derivative at each
target point. Summing the costs of all branches uses no multiplicity bound. -/
theorem CutoffTransport.total [MeasurableSpace Y] {v : Y → ℝ} {ν μ : Measure Y}
    (h : CutoffTransport d B K L v ν μ) (hk : 0 ≤ K) :
    IsFiniteMeasure μ ∧ μ.real univ ≤ B * K^(d-1) := by
  obtain ⟨chart,n,P,hc,hμ,ha,_,hat,hB⟩ := h.pieces
  have hsum (y : Y) :
      ENNReal.ofReal ((chartSlope chart v y)^d) ≤ ∑ i, (P i).cost chart y := by
    rcases (h.nonneg y).eq_or_lt with he | hp
    · have hmin : IsLocalMin (v ∘ chart y) 0 := by
        filter_upwards with z
        simp only [Function.comp_apply, hc, ← he]
        exact h.nonneg _
      simp [chartSlope, hmin.fderiv_eq_zero, zero_pow h.dimension.ne']
    · obtain ⟨i,x,rfl,he⟩ := hat y hp
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (P j).cost chart ((P i).map x))
        (fun _ _ => zero_le) (Finset.mem_univ i))
      rw [EnergyPiece.cost, indicator_of_mem (mem_range_self x)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((ha i).contact hc x he) d)
  have hbound : μ univ ≤ ENNReal.ofReal (B * K^(d-1)) := by
    rw [hμ _ MeasurableSet.univ, Measure.restrict_univ, mul_comm B, ENNReal.ofReal_mul
      (pow_nonneg hk _)]
    calc
      _ ≤ ∫⁻ y, ∑ i, (P i).cost chart y ∂ν := lintegral_mono hsum
      _ = ∑ i, ∫⁻ y, (P i).cost chart y ∂ν :=
        lintegral_finsetSum' _ (f := fun i => (P i).cost chart) fun i _ => (ha i).measurable
      _ ≤ ∑ i, ENNReal.ofReal (K^(d-1)) * (P i).sourceEnergy :=
        Finset.sum_le_sum fun i _ => (ha i).integral hk
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_right hB.budget _
  refine ⟨(isFiniteMeasure_iff μ).mpr (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top), ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg h.budget (pow_nonneg hk _))] at hreal
  exact hreal

/-- The number of halvings needed to see a fixed fraction of the oscillation. -/
theorem dyadic_depth (hL : 1 ≤ L) :
    ∃ n : ℕ, 4 * L ≤ (2 : ℝ)^n ∧ (n : ℝ) ≤ 3 * (1 + Real.log L) := by
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near hL (by norm_num : (1 : ℝ) < 2)
  have hlog := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at hlog
  have hhalf : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  refine ⟨n+3, ?_, ?_⟩
  · rw [pow_add]
    rw [pow_succ] at h₂
    linarith
  · push_cast
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) n),
      Real.log_nonneg hL]

/-- The two means start at a common large ball. At depth `i` their averaging regions
lie within distance `1 / (4 * 2^i)` of their respective centers. We only ask for
preservation of one-sided pointwise bounds. The last two fields of the existential
are the one-scale Poincaré comparisons in the required directions. -/
def MeanComparison (v : Y → ℝ) (x y : Y) (d : ℕ) (A E : ℝ) : Prop :=
  ∃ (a b : ℕ → ℝ) (e : ℝ), 0 ≤ e ∧ e^d ≤ E ∧ a 0 = b 0 ∧
    (∀ (i : ℕ) (c : ℝ), (∀ z ∈ ball x (1 / (4 * 2^i)), c ≤ v z) → c ≤ a i) ∧
    (∀ (i : ℕ) (c : ℝ), (∀ z ∈ ball y (1 / (4 * 2^i)), v z ≤ c) → b i ≤ c) ∧
    (∀ i, a (i+1) - a i ≤ A * e) ∧ (∀ i, b i - b (i+1) ≤ A * e)

section Poincare
variable [MeasurableSpace Y] {v : Y → ℝ} {ν μ : Measure Y} {D Λ : ℝ}

/-- Local volume doubling and a weak Poincaré inequality at the critical
exponent, with dilation `Λ`. The scale factors cancel in the normalized
inequality by local Euclidean volume comparison. -/
structure LocalPoincare (v : Y → ℝ) (ν μ : Measure Y) (d : ℕ) (A D Λ ρ : ℝ) : Prop where
  radius : 0 < ρ
  small : ρ ≤ 1 / 16
  constant : 0 ≤ A
  factor : 0 ≤ D
  dilation : 1 ≤ Λ
  pos : ∀ x r, 0 < r → r ≤ 4 * ρ → ν (ball x r) ≠ 0
  finite : ∀ x r, 0 < r → r ≤ 4 * ρ → ν (ball x r) ≠ ∞
  integrable : ∀ x r, 0 < r → r ≤ 2 * ρ → IntegrableOn v (ball x r) ν
  doubling : ∀ x r, 0 < r → r ≤ 2 * ρ →
    ν.real (ball x (2 * r)) ≤ D * ν.real (ball x r)
  poincare : ∀ x r, 0 < r → r ≤ 2 * ρ →
    (∫ z in ball x r, |v z - (⨍ w in ball x r, v w ∂ν)| ∂ν) ≤
      ν.real (ball x r) * (A * (μ.real (ball x (Λ * r)))^((d : ℝ)⁻¹))

omit [MetricSpace Y] in
/-- Basic comparison of means on nested measurable regions. -/
theorem means_on_nested {s t : Set Y} (hst : s ⊆ t) (hs : ν s ≠ 0)
    (hs' : ν s ≠ ∞) (ht' : ν t ≠ ∞) (hi : IntegrableOn v t ν) :
    ν.real s * |(⨍ w in s, v w ∂ν) - (⨍ w in t, v w ∂ν)| ≤
      ∫ z in t, |v z - (⨍ w in t, v w ∂ν)| ∂ν := by
  let c := ⨍ w in t, v w ∂ν
  have hp : 0 < ν.real s := ENNReal.toReal_pos hs hs'
  have hic : IntegrableOn (fun _ => c) t ν := integrableOn_const ht'
  have hident : ν.real s * ((⨍ w in s, v w ∂ν) - c) = ∫ z in s, v z - c ∂ν := by
    rw [integral_sub (hi.mono_set hst).integrable (hic.mono_set hst).integrable,
      setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_sub,
      mul_inv_cancel_left₀ hp.ne']
  rw [← abs_of_pos hp, ← abs_mul, hident]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_set (hi.sub hic).integrable.abs
  · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
  · exact Filter.Eventually.of_forall fun _ => @hst _

namespace LocalPoincare

variable [IsFiniteMeasure μ]

/-- The first comparison is allowed to change center by up to half of
the parent radius. Two applications of doubling cover this case. -/
theorem step (h : LocalPoincare v ν μ d A D Λ ρ) {x c z : Y} {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 2 * ρ) (hcx : dist c x ≤ ρ) (hcz : dist c z ≤ r / 2) :
    |(⨍ w in ball z (r/2), v w ∂ν) - (⨍ w in ball c r, v w ∂ν)| ≤
      D^2 * A * (μ.real (ball x ((1 + 2 * Λ) * ρ)))^((d : ℝ)⁻¹) := by
  have hD := h.factor
  have hA := h.constant
  have hsmall : ball z (r/2) ⊆ ball c r := ball_subset_ball' (by rw [dist_comm]; linarith)
  have hlarge : ball c r ⊆ ball z (2*r) := ball_subset_ball' (by linarith)
  have hs := h.pos z (r/2) (by positivity) (by linarith)
  have hs' := h.finite z (r/2) (by positivity) (by linarith)
  have ht' := h.finite c r hr (by linarith)
  have hbound : ν.real (ball c r) ≤ D^2 * ν.real (ball z (r/2)) := by
    have h₁ := h.doubling z (r/2) (by positivity) (by linarith)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁
    calc
      _ ≤ ν.real (ball z (2*r)) :=
        measureReal_mono hlarge (h.finite z _ (by positivity) (by linarith))
      _ ≤ D * ν.real (ball z r) := h.doubling z r hr hr'
      _ ≤ D * (D * ν.real (ball z (r/2))) := mul_le_mul_of_nonneg_left h₁ hD
      _ = _ := by ring
  have hinc : ball c (Λ * r) ⊆ ball x ((1 + 2 * Λ) * ρ) := by
    apply ball_subset_ball'
    linarith [mul_le_mul_of_nonneg_left hr' (zero_le_one.trans h.dilation)]
  have hroot := Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (μ := μ) hinc)
    (show 0 ≤ (d : ℝ)⁻¹ by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ν.real (ball z (r/2)) from ENNReal.toReal_pos hs hs')
  refine (means_on_nested hsmall hs hs' ht' (h.integrable c r hr hr')).trans ?_
  refine (h.poincare c r hr hr').trans ?_
  refine (mul_le_mul hbound (mul_le_mul_of_nonneg_left hroot hA)
    (mul_nonneg hA (Real.rpow_nonneg measureReal_nonneg _))
    (mul_nonneg (sq_nonneg _) measureReal_nonneg)).trans ?_
  exact le_of_eq (by ring)

private noncomputable def means (v : Y → ℝ) (ν : Measure Y) (x z : Y) (ρ : ℝ)
    (i : ℕ) : ℝ :=
  ⨍ w in ball (if i = 0 then x else z) (2 * ρ / 2^i), v w ∂ν

private theorem chain (h : LocalPoincare v ν μ d A D Λ ρ) {x z : Y}
    (hz : dist z x ≤ ρ) (i : ℕ) :
    (∃ w ∈ ball z (1 / (4 * 2^i)), v w ≤ means v ν x z ρ i) ∧
    (∃ w ∈ ball z (1 / (4 * 2^i)), means v ν x z ρ i ≤ v w) ∧
    |means v ν x z ρ (i+1) - means v ν x z ρ i| ≤
      D^2 * A * (μ.real (ball x ((1 + 2 * Λ) * ρ)))^((d : ℝ)⁻¹) := by
  let c := if i = 0 then x else z
  let r := 2 * ρ / 2^i
  have hρ := h.radius
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 2 * ρ := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hcx : dist c x ≤ ρ := by unfold c; split <;> simp [hz,hρ.le]
  have hcz : dist c z ≤ r / 2 := by
    by_cases hi : i = 0
    · simp [c,r,hi,dist_comm x z,hz]
    · simp only [c, hi, ite_false, dist_self]; positivity
  have hinc : ball c r ⊆ ball z (1 / (4 * 2^i)) := by
    apply ball_subset_ball'
    have hscale : 2 * r ≤ 1 / (4 * 2^i) := by
      unfold r
      rw [← mul_div_assoc, ← div_div 1 4]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [h.small]
    linarith
  have hpos := h.pos c r hr (by linarith)
  have hfin := h.finite c r hr (by linarith)
  obtain ⟨u,hu,hule⟩ := exists_le_setAverage hpos hfin (h.integrable c r hr hr')
  obtain ⟨w,hw,hwle⟩ := exists_setAverage_le hpos hfin (h.integrable c r hr hr')
  refine ⟨⟨u,hinc hu,hule⟩,⟨w,hinc hw,hwle⟩,?_⟩
  simpa only [means, c, r, Nat.succ_ne_zero, ite_false, pow_succ (2 : ℝ) i, div_div]
    using h.step hr hr' hcx hcz

theorem comparison (h : LocalPoincare v ν μ d A D Λ ρ) (hd : 0 < d)
    {x y : Y} (hy : y ∈ ball x ρ) :
    MeanComparison v x y d (D^2 * A) (μ.real (ball x ((1 + 2 * Λ) * ρ))) := by
  have hx : dist x x ≤ ρ := by simpa using h.radius.le
  have hz : dist y x ≤ ρ := (mem_ball.mp hy).le
  refine ⟨means v ν x x ρ, means v ν x y ρ, (μ.real (ball x ((1 + 2 * Λ) * ρ)))^((d : ℝ)⁻¹),
    Real.rpow_nonneg measureReal_nonneg _, (Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne').le,
    by simp [means], ?_, ?_, ?_, ?_⟩
  · intro i c hc
    obtain ⟨z,hz',hz''⟩ := (h.chain hx i).1
    exact (hc z hz').trans hz''
  · intro i c hc
    obtain ⟨z,hz',hz''⟩ := (h.chain hz i).2.1
    exact hz''.trans (hc z hz')
  · intro i
    exact (abs_sub_le_iff.mp (h.chain hx i).2.2).1
  · intro i
    exact (abs_sub_le_iff.mp (h.chain hz i).2.2).2

end LocalPoincare

end Poincare

/-- The cost in the larger ball of separating a point where the cutoff is one
from a nearby point where the cutoff vanishes. -/
theorem MeanComparison.cost {v : Y → ℝ} {x y : Y} {E : ℝ}
    (h : MeanComparison v x y d A E) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hlip : ∀ p q, v p - v q ≤ 4 * L * dist p q) (hx : v x = 1) (hy : v y = 0) :
    1 ≤ (12 * A)^d * (1 + Real.log L)^d * E := by
  obtain ⟨a,b,e,he,heE,hstart,ha,hb,hda,hdb⟩ := h
  obtain ⟨n, hn, hdepth⟩ := dyadic_depth hL
  have hs : ∀ i : ℕ, a i - b i ≤ 2 * i * (A * e) := by
    intro i
    induction i with
    | zero => simp [hstart]
    | succ i ih =>
      push_cast
      linarith [hda i, hdb i]
  have hL' : 0 ≤ L := by linarith
  have hosc (p q : Y) (hpq : dist p q < 1 / (4 * 2^n)) : v p - v q ≤ 1 / 4 := by
    refine (hlip p q).trans ((mul_le_mul_of_nonneg_left hpq.le (by positivity)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have ha' : 3 / 4 ≤ a n := by
    apply ha
    intro z hz
    have hz' := hosc x z (by rw [dist_comm]; exact hz)
    linarith
  have hb' : b n ≤ 1 / 4 := by
    apply hb
    intro z hz
    have hz' := hosc z y hz
    linarith
  have hbig : 1 ≤ 12 * A * (1 + Real.log L) * e := by
    linarith [hs n, mul_le_mul_of_nonneg_right hdepth (mul_nonneg hA he)]
  have hpow := pow_le_pow_left₀ (by norm_num) hbig d
  rw [one_pow, mul_pow, mul_pow (12 * A)] at hpow
  have := Real.log_nonneg hL
  exact hpow.trans (mul_le_mul_of_nonneg_left heE (by positivity))

/-- Sampling a connected set at equally spaced distances. The disjoint balls
need not lie in the set. -/
theorem separated_balls {x y : Y} (hc : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S) (hR : 0 < R) :
    ∃ (n : ℕ) (p : Fin n → Y), dist x y ≤ 2 * R * n ∧ (∀ i, p i ∈ S) ∧
      Pairwise (fun i j => Disjoint (ball (p i) R) (ball (p j) R)) := by
  let m := ⌊dist x y / (2 * R)⌋₊
  have hex (i : Fin (m+1)) : ∃ z ∈ S, dist x z = (i.val : ℝ) * (2 * R) := by
    apply hc.intermediate_value hx hy
      (f := fun z => dist x z) (continuous_const.dist continuous_id).continuousOn
    constructor
    · simp only [dist_self]
      positivity
    · apply (le_div_iff₀ (by positivity : 0 < 2 * R)).mp
      have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  choose p hp hd using hex
  have hsep (i j : Fin (m+1)) (hij : i < j) : R + R ≤ dist (p i) (p j) := by
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    have ht := dist_triangle x (p i) (p j)
    rw [hd, hd] at ht
    linarith [mul_le_mul_of_nonneg_right hstep hR.le]
  refine ⟨m+1, p, ?_, hp, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 2 * R)]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ball_disjoint_ball (hsep i j hlt)
    · exact (ball_disjoint_ball (hsep j i hgt)).symm

/-- Uniform local cost against a finite Borel measure bounds the length of any
chord of the connected set. -/
theorem dist_le_of_ball_cost [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {x y : Y} (hc : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    (hR : 0 < R) (hA : 0 ≤ A) (hcost : ∀ z ∈ S, 1 ≤ A * μ.real (ball z R)) :
    dist x y ≤ 2 * R * (A * μ.real univ) := by
  obtain ⟨n,p,hd,hp,hdj⟩ := separated_balls hc hx hy hR
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i, A * μ.real (ball (p i) R) :=
      Finset.sum_le_sum fun i _ => hcost (p i) (hp i)
    _ = A * μ.real (⋃ i, ball (p i) R) := by
      rw [← Finset.mul_sum, measureReal_iUnion_fintype hdj (fun _ => measurableSet_ball)]
    _ ≤ A * μ.real univ := mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hA

/-- Analysis inputs at scale `ρ`. Here `S` and `T` are the half-ball and full-ball
images. The finite measure is the critical energy of the transported cutoff.
The source inputs are pointwise gradient and volume bounds. The scale
`ρ ≤ 1 / 16` is chosen in advance, within the range of local geometry. -/
structure EnergyData (d : ℕ) (C K L ρ : ℝ) (S T : Set Y) : Prop where
  connected : IsPreconnected S
  segments : HasSegments Y
  scale : 1 ≤ L
  distortion : 0 ≤ K
  analysis :
    letI := borel Y
    ∃ (v : Y → ℝ) (ν μ : Measure Y) (A B D Λ : ℝ),
      2 * ((1 + 2 * Λ) * ρ) * (12 * (D^2 * A))^d * B ≤ C ∧
      (∀ x ∈ S, v x = 1) ∧ (∀ y ∉ T, v y = 0) ∧
      CutoffTransport d B K L v ν μ ∧
      LocalPoincare v ν μ d A D Λ ρ

/-- The diameter estimate in pointwise form. -/
theorem EnergyData.dist_le {x y : Y} (e : EnergyData d C K L ρ S T)
    (h : ∀ q : Y, ¬ ball q ρ ⊆ T) (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ C * K^(d-1) * (1 + Real.log L)^d := by
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨v,ν,μ,a,B,D,Λ,hC,h₁,h₀,htrans,hm⟩ := e.analysis
  let R := (1 + 2 * Λ) * ρ
  let A := D^2 * a
  have hR : 0 < R :=
    mul_pos (by linarith [hm.dilation] : 0 < 1 + 2 * Λ) hm.radius
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hm.constant
  have hlip := htrans.lip e.segments (zero_le_one.trans e.scale)
  obtain ⟨hμ,hup⟩ := htrans.total e.distortion
  have hlog := Real.log_nonneg e.scale
  have hcost (z : Y) (hz : z ∈ S) :
      1 ≤ (12 * A)^d * (1 + Real.log L)^d * μ.real (ball z R) := by
    obtain ⟨w,hw,hw'⟩ := not_subset.mp (h z)
    exact (hm.comparison htrans.dimension hw).cost hA e.scale hlip (h₁ z hz) (h₀ w hw')
  have hK := pow_nonneg e.distortion (d-1)
  calc
    dist x y ≤ 2 * R * ((12 * A)^d * (1 + Real.log L)^d * μ.real univ) :=
      dist_le_of_ball_cost μ e.connected hx hy hR (by positivity) hcost
    _ ≤ 2 * R * ((12 * A)^d * (1 + Real.log L)^d * (B * K^(d-1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup (by positivity)) (by positivity)
    _ = 2 * R * (12 * A)^d * B * K^(d-1) * (1 + Real.log L)^d := by ring
    _ ≤ C * K^(d-1) * (1 + Real.log L)^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hK) (by positivity)

end OneSided
