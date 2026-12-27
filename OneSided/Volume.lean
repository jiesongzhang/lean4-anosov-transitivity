module

public import OneSided.Plaques
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Backward volumes and holes in transported disks

The measure can be the sum of the intrinsic stable volumes over all stable
leaves, with no finiteness requirement on the whole space. The proof uses
only its restrictions to leafwise bounded sets.

The geometric inputs below separate access to individual reference disks
from the uniform comparison. Only a *local* time of access is required.
Area errors may converge at unrelated rates for different holonomies.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Function

namespace OneSided

/-- Radius is intrinsic and the comparison is between points on one leaf. -/
def leafBall {X : Type*} (leaf : X → X → Prop) (d : X → X → ℝ) (x : X)
    (r : ℝ) : Set X := {y | leaf x y ∧ d x y < r}

/-- Backward volume at time `n`. -/
noncomputable def backwardMass {X : Type*} [MeasurableSpace X] (f : X → X)
    (μ : Measure X) (s : Set X) (n : ℕ) : ℝ := μ.real ((f^[n]) ⁻¹' s)

/-- A possibly many-to-one map on a countable cover by measurable
injectivity sets. Change of variables is needed only on injective pieces. -/
def BranchChange {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s t : Set X) (J : X → ℝ≥0∞) : Prop :=
  ∃ (F : X → X) (U : ℕ → Set X),
    t ⊆ F '' s ∧ (⋃ i, U i) = s ∧
    (∀ i, MeasurableSet (U i)) ∧ (∀ i, InjOn F (U i)) ∧
    ∀ u ⊆ s, MeasurableSet u → InjOn F u →
      μ (F '' u) ≤ ∫⁻ x in u, J x ∂μ

private theorem lintegral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J : X → ℝ≥0∞} {s : Set X} {C : ℝ≥0∞} (h : ∀ x ∈ s, J x ≤ C) :
    ∫⁻ x in s, J x ∂μ ≤ C * μ s :=
  (setLIntegral_mono (g := fun _ => C) measurable_const h).trans_eq (setLIntegral_const _ _)

private theorem to_mass_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {C : ℝ} (h : μ t ≤ ENNReal.ofReal C * μ s)
    (hs : μ s ≠ ∞) (hc : 0 ≤ C) : μ.real t ≤ C * μ.real s := by
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hl

/-- Disjointify on the source and use subadditivity on the target.
The count of inverse branches does not appear in the resulting estimate. -/
theorem BranchChange.bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {J : X → ℝ≥0∞} {C : ℝ} (h : BranchChange μ s t J)
    (hs : μ s ≠ ∞) (hc : 0 ≤ C) (hj : ∀ x ∈ s, J x ≤ ENNReal.ofReal C) :
    μ.real t ≤ C * μ.real s := by
  obtain ⟨F, U, himg, hu, hm, hf, hcv⟩ := h
  let D := disjointed U
  have hd : (⋃ i, D i) = s := iUnion_disjointed.trans hu
  have hds (i) : D i ⊆ s := (subset_iUnion D i).trans hd.subset
  have hdm (i) : MeasurableSet (D i) := MeasurableSet.disjointed hm i
  have hb (i) : μ (F '' D i) ≤ ENNReal.ofReal C * μ (D i) :=
    (hcv _ (hds i) (hdm i) ((hf i).mono (disjointed_subset U i))).trans
      (lintegral_bound fun x hx => hj x (hds i hx))
  apply to_mass_bound _ hs hc
  calc
    μ t ≤ μ (F '' s) := measure_mono himg
    _ = μ (⋃ i, F '' D i) := by rw [← image_iUnion, hd]
    _ ≤ ∑' i, μ (F '' D i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal C * μ (D i) := tsum_le_tsum hb
    _ = ENNReal.ofReal C * μ s := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed U) hdm, hd]

/-- Geometric data for a family of slides. The index `a` specifies both
the disk and the slide. The natural parameter of `Small` labels source
scales. Reference disks are chosen small enough for one local translate
of each disk to fit inside a unit ball. A slide in reverse is only used
on the image of an injective local projection. -/
structure BackwardVolume (α : Type*) (Small : ℕ → α → Prop) (Covers : α → Prop) where
  M : Type
  [metric : MetricSpace M]
  [ambientCompact : CompactSpace M]
  [meas : MeasurableSpace M]
  g : M ≃ₜ M
  P : Repeller g
  measurable : Measurable g
  μ : Measure M
  leaf : M → M → Prop
  d : M → M → ℝ
  trans : ∀ {x y z}, leaf x y → leaf y z → leaf x z
  triangle : ∀ x y z, leaf x y → leaf y z → |d x z - d x y| ≤ d y z
  /-- Points at every prescribed distance on a complete noncompact leaf. -/
  radial : ∀ x t, 0 ≤ t → ∃ y, leaf x y ∧ d x y = t
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < 1
  contract : ∀ x y, leaf x y → leaf (g x) (g y) ∧ d (g x) (g y) ≤ θ * d x y
  source : α → Set M
  target : α → Set M
  ρ : ℝ
  ρ_pos : 0 < ρ
  covered : ∀ a, Covers a → ∃ z, leafBall leaf d z ρ ⊆ target a
  target_finite : ∀ a n, μ ((g^[n]) ⁻¹' target a) ≠ ∞
  unit_meas : ∀ z, MeasurableSet (leafBall leaf d z 1)
  unit_finite : ∀ z n, μ ((g^[n]) ⁻¹' leafBall leaf d z 1) ≠ ∞
  H : ℝ
  H_ge : 1 ≤ H
  /-- A bounded inverse stable Jacobian and one-step change of variables. -/
  invJac : M → ℝ≥0∞
  invJac_bound : ∀ x, invJac x ≤ ENNReal.ofReal H
  inverse_change : ∀ z (n : ℕ), μ (g ⁻¹' ((g^[n]) ⁻¹' leafBall leaf d z 1)) ≤
      ∫⁻ x in (g^[n]) ⁻¹' leafBall leaf d z 1, invJac x ∂μ
  slide : Set M → Set M → Prop
  original : ∀ a, slide (source a) (target a)
  /-- For a fixed slide, `r n x` bounds the track diameter after
  pullback and `J n` is its absolute stable Jacobian. Local Jacobians
  approach one as the track diameter decreases. -/
  germs : ∀ s t, slide s t →
      ∃ (J : ℕ → M → ℝ≥0∞) (r : ℕ → M → ℝ) (R : ℝ),
        (∀ n, μ ((g^[n]) ⁻¹' s) ≠ ∞) ∧
        (∀ n, BranchChange μ ((g^[n]) ⁻¹' s) ((g^[n]) ⁻¹' t) (J n)) ∧
        (∀ n x, x ∈ (g^[n]) ⁻¹' s → r n x ≤ θ ^ n * R) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n x, x ∈ (g^[n]) ⁻¹' s →
          r n x < δ → J n x ≤ ENNReal.ofReal (1+ε)
  count : ℕ
  ref : Fin count → Set M
  ref_pos : ∀ i n, 0 < backwardMass g μ (ref i) n
  ref_finite : ∀ i n, μ ((g^[n]) ⁻¹' ref i) ≠ ∞
  unstable : M → M → Prop
  du : M → M → ℝ
  ucontract : ∀ x y, unstable x y →
      unstable (g.symm x) (g.symm y) ∧ du (g.symm x) (g.symm y) ≤ θ * du x y
  ambient_dist : ∀ x y, unstable x y → dist x y ≤ du x y
  tracks : ∀ a y, y ∈ target a → ∃ x ∈ source a, unstable x y
  /-- Local product boxes on the original manifold. -/
  boxes : ∀ z, ∃ U : Set M, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, ∀ r ∈ U, ∃ y ∈ leafBall leaf d w (1/4), unstable r y ∧ du r y ≤ 1
  /-- The fixed reference disks fit in unit balls after local holonomy,
  for centers in a small neighborhood of the relevant piece of R. -/
  reference_boxes : ∀ i, ∃ (W : Set M) (η : ℝ), IsOpen W ∧ (W ∩ P.R).Nonempty ∧ 0 < η ∧
      ∀ r ∈ W, ∀ y, unstable r y → du r y < η →
        ∃ s ⊆ leafBall leaf d y 1, slide s (ref i)
  /-- The closure of all backward source centers stays in the basin. -/
  K₁ : Set M
  compact₁ : IsCompact K₁
  center : α → M
  center_mem : ∀ a (m : ℕ), g.symm^[m] (center a) ∈ K₁
  /-- Smallness controls the original disk, before any pullback. -/
  source_scale : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ a, Small k a →
      source a ⊆ leafBall leaf d (center a) δ
  invLip : ℝ
  invLip_pos : 0 < invLip
  inverse_lip : ∀ x y, leaf x y →
      leaf (g.symm x) (g.symm y) ∧ d (g.symm x) (g.symm y) ≤ invLip * d x y
  /-- Local domain of a reverse projection from a reference disk. -/
  projection_germ : ∀ z ∈ K₁, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 z,
      leafBall leaf d w δ ⊆ P.basin ∧
      ∀ a (m : ℕ), (g^[m]) ⁻¹' source a ⊆ leafBall leaf d w δ →
        ∃ i, ∃ s ⊆ ref i, slide s ((g^[m]) ⁻¹' source a)

namespace BackwardVolume

attribute [local instance] metric ambientCompact meas

variable {α : Type*} {Small : ℕ → α → Prop} {Covers : α → Prop}
    (v : BackwardVolume α Small Covers)

abbrev top : TopologicalSpace v.M := inferInstance
abbrev f : v.M → v.M := v.g
abbrev back : v.M → v.M := v.g.symm
abbrev R : Set v.M := v.P.R
abbrev basin : Set v.M := v.P.basin
theorem onto : Function.Surjective v.f := v.g.surjective

abbrev ball (x : v.M) (r : ℝ) := leafBall v.leaf v.d x r

noncomputable abbrev V (s : Set v.M) (n : ℕ) := backwardMass v.f v.μ s n

theorem pullback (s : Set v.M) (m n : ℕ) :
    v.V ((v.f^[m]) ⁻¹' s) n = v.V s (m+n) := by
  simp only [V, backwardMass, Function.iterate_add, Set.preimage_comp]

/-- Bounded inverse Jacobian gives the one-step estimate on all
pullbacks of each unit ball. -/
theorem step (z : v.M) (n : ℕ) :
    v.V (v.ball z 1) (n+1) ≤ v.H * v.V (v.ball z 1) n := by
  unfold V backwardMass
  rw [Function.iterate_succ, Set.preimage_comp]
  refine to_mass_bound ((v.inverse_change z n).trans ?_) (v.unit_finite _ _)
    (zero_le_one.trans v.H_ge)
  exact lintegral_bound (fun x _ => v.invJac_bound x)

/-- Area inequality for each fixed slide. The uniform Jacobian bound
is applied only after that slide's tracks have become short. -/
theorem area (s t : Set v.M) (h : v.slide s t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, v.V t n ≤ (1+ε) * v.V s n := by
  obtain ⟨J, r, R, hs, hcv, hr, hJ⟩ := v.germs s t h
  obtain ⟨δ, hδ, hlocal⟩ := hJ ε hε
  have h₀ : Tendsto (fun m : ℕ => v.θ ^ m * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one v.θ_nonneg v.θ_lt).mul_const R
  filter_upwards [h₀.eventually (gt_mem_nhds hδ)] with n hn
  exact (hcv n).bound (hs n) (by positivity) (fun x hx =>
    hlocal n x hx ((hr n x hx).trans_lt hn))

theorem contraction (x y : v.M) (h : v.leaf x y) (m : ℕ) :
    v.leaf (v.f^[m] x) (v.f^[m] y) ∧
      v.d (v.f^[m] x) (v.f^[m] y) ≤ v.θ ^ m * v.d x y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    obtain ⟨hl, hd⟩ := v.contract _ _ ih.1
    exact ⟨hl, hd.trans (mul_le_mul_of_nonneg_left ih.2 v.θ_nonneg)⟩

theorem unstable_contraction (x y : v.M) (h : v.unstable x y) (m : ℕ) :
    v.unstable (v.back^[m] x) (v.back^[m] y) ∧
      v.du (v.back^[m] x) (v.back^[m] y) ≤ v.θ ^ m * v.du x y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    obtain ⟨hl, hd⟩ := v.ucontract _ _ ih.1
    exact ⟨hl, hd.trans (mul_le_mul_of_nonneg_left ih.2 v.θ_nonneg)⟩

/-- A short unstable leg has ambient backward convergence. -/
theorem converges {x y : v.M} (h : v.unstable x y) : Asymptotic v.back x y := by
  have h₀ : Tendsto (fun n : ℕ => v.θ ^ n * v.du x y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one v.θ_nonneg v.θ_lt).mul_const (v.du x y)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h₀
  obtain ⟨hl,hd⟩ := v.unstable_contraction _ _ h n
  exact (v.ambient_dist _ _ hl).trans hd

/-- Saturation applies also to the pulled-back slides. -/
theorem saturated (a : α) (m : ℕ) (hs : (v.f^[m]) ⁻¹' v.source a ⊆ v.basin) :
    (v.f^[m]) ⁻¹' v.target a ⊆ v.basin := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := v.tracks a (v.f^[m] y) hy
  have he : Function.LeftInverse v.f v.back := v.g.right_inv
  have hb : v.back^[m] x ∈ v.basin := hs (by
    rw [mem_preimage, he.iterate m]
    exact hx)
  have hu := (v.unstable_contraction _ _ hxy m).1
  rw [(show Function.LeftInverse v.back v.f from v.g.left_inv).iterate m] at hu
  apply v.P.unstable hb
  change Asymptotic v.back y (v.back^[m] x)
  simpa only [Asymptotic, dist_comm] using v.converges hu

def K := closure {z | v.ball z 1 ⊆ v.basin}
theorem compact : IsCompact v.K := isClosed_closure.isCompact

theorem centers (z : v.M) (h : v.ball z 1 ⊆ v.basin) : z ∈ v.K := subset_closure h

/-- Even limits of centers with a unit ball in the basin remain in it. -/
theorem centers_inside : v.K ⊆ v.basin := by
  intro z hz
  obtain ⟨U,ho,hzU,hbox⟩ := v.boxes z
  obtain ⟨w,hwU,hw⟩ := mem_closure_iff.mp hz U ho hzU
  obtain ⟨y,hy,hzy,_⟩ := hbox w hwU z hzU
  have hyb : y ∈ v.basin := hw ⟨hy.1, hy.2.trans (by norm_num)⟩
  exact v.P.unstable hyb (v.converges hzy)

/-- Uniform entrance near the repeller followed by a product box.
Continuity of just one fixed iterate supplies the open margin. -/
theorem products (z : v.M) (hz : z ∈ v.K) :
    ∃ (l : ℕ) (U : Set v.M), IsOpen U ∧ (U ∩ v.R).Nonempty ∧
      ∀ r ∈ U ∩ v.R, ∀ᶠ w in 𝓝 z,
        ∃ y ∈ v.ball (v.back^[l] w) (1/4), v.unstable r y ∧ v.du r y ≤ 1 := by
  choose U ho hu hbox using v.boxes
  let O := ⋃ a ∈ v.R, U a
  obtain ⟨n,hn⟩ := v.P.entrance (U := O)
    (isOpen_biUnion fun a _ => ho a) (fun a ha => mem_iUnion₂.mpr ⟨a,ha,hu a⟩)
  obtain ⟨m,hm⟩ := v.P.mem_basin.mp (v.centers_inside hz)
  have he : Function.LeftInverse v.f v.back := v.g.right_inv
  have hmem : v.back^[n+m] z ∈ O := by
    apply hn
    change v.f^[n] (v.back^[n+m] z) ∈ v.P.V
    rwa [Function.iterate_add_apply, he.iterate n]
  obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp hmem
  refine ⟨n+m, U a, ho a, ⟨a,hu a,ha⟩, fun r hr => ?_⟩
  filter_upwards [((ho a).preimage (v.g.symm.continuous.iterate (n+m))).mem_nhds ha']
    with w hw
  exact hbox a _ hw r hr.1

/-- Fixed inverse iterates preserve arbitrarily small source scales. -/
theorem small_source (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ a, Small k a → (v.f^[m]) ⁻¹' v.source a ⊆ v.ball (v.back^[m] (v.center a)) δ := by
  have hL := v.invLip_pos
  obtain ⟨k,hk⟩ := v.source_scale (δ/v.invLip^m) (by positivity)
  refine ⟨k, fun a ha y hy => ?_⟩
  have h := hk a ha hy
  have hiter : ∀ n : ℕ, v.leaf (v.back^[n] (v.center a)) (v.back^[n] (v.f^[m] y)) ∧
      v.d (v.back^[n] (v.center a)) (v.back^[n] (v.f^[m] y)) ≤
        v.invLip^n * v.d (v.center a) (v.f^[m] y) := by
    intro n
    induction n with
    | zero => simpa using h.1
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      obtain ⟨hl,hd⟩ := v.inverse_lip _ _ ih.1
      exact ⟨hl,hd.trans (mul_le_mul_of_nonneg_left ih.2 hL.le)⟩
  have hm := hiter m
  rw [(show Function.LeftInverse v.back v.f from v.g.left_inv).iterate m] at hm
  exact ⟨hm.1, hm.2.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h.2)⟩

/-- Transport a unit ball backward long enough to pick up a translate
of any prescribed reference disk. First align with R in one product box,
then use an arbitrarily late relative visit in the repeller. -/
theorem access (i : Fin v.count) (z : v.M) (hz : z ∈ v.K) :
    ∃ l : ℕ, ∀ᶠ w in 𝓝 z,
      ∃ s ⊆ (v.f^[l]) ⁻¹' v.ball w 1, v.slide s (v.ref i) := by
  obtain ⟨l,U,hU,hu,hmeet⟩ := v.products z hz
  obtain ⟨W,η,hW,hw,hη,hbox⟩ := v.reference_boxes i
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one v.θ_nonneg v.θ_lt
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hpow.eventually (gt_mem_nhds (lt_min hη (show (0:ℝ) < 1/2 by positivity))))
  obtain ⟨m,hm,r,hr,hvisit⟩ := v.P.visits U W hU hW hu hw N
  obtain ⟨hsmall,htiny⟩ := lt_min_iff.mp (hN m hm)
  refine ⟨l+m, ?_⟩
  filter_upwards [hmeet r hr] with w hx
  obtain ⟨y,hy,hry,hd⟩ := hx
  obtain ⟨hlu,hdu⟩ := v.unstable_contraction r y hry m
  have huv : v.du (v.back^[m] r) (v.back^[m] y) < η :=
    hdu.trans_lt ((mul_le_of_le_one_right (pow_nonneg v.θ_nonneg m) hd).trans_lt hsmall)
  obtain ⟨s,hs,hsr⟩ := hbox _ hvisit _ hlu huv
  refine ⟨s, ?_, hsr⟩
  intro x hxs
  obtain ⟨hly,hdy⟩ := v.contraction _ _ (hs hxs).1 m
  have he : Function.LeftInverse v.f v.back := v.g.right_inv
  change v.leaf (v.f^[m] (v.back^[m] y)) (v.f^[m] x) at hly
  change v.d (v.f^[m] (v.back^[m] y)) (v.f^[m] x) ≤ _ at hdy
  rw [he.iterate m y] at hly hdy
  have hlt := hdy.trans_lt
    ((mul_le_of_le_one_right (pow_nonneg v.θ_nonneg m) (hs hxs).2.le).trans_lt htiny)
  have hsml : v.d (v.back^[l] w) (v.f^[m] x) < 1 := by
    have htri := (abs_le.mp (v.triangle _ _ _ hy.1 hly)).2
    change v.d (v.back^[l] w) _ - v.d (v.back^[l] w) _ ≤ _ at htri
    have hmid : v.d (v.back^[l] w) y < 1/4 := hy.2
    linarith only [htri,hmid,hlt]
  obtain ⟨hleaf,hdist⟩ := v.contraction (v.back^[l] w) _ (v.trans hy.1 hly) l
  rw [he.iterate l w] at hleaf hdist
  rw [mem_preimage, Function.iterate_add_apply]
  have hfin : v.θ ^ l * v.d (v.back^[l] w) (v.f^[m] x) < 1 := by
    rcases (pow_nonneg v.θ_nonneg l).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact zero_lt_one
    · exact (mul_lt_mul_of_pos_left hsml h).trans_le (by
        rw [mul_one]
        exact pow_le_one₀ v.θ_nonneg v.θ_lt.le)
  exact ⟨hleaf, hdist.trans_lt hfin⟩

/-- Compactness turns projection germs into a uniform source scale,
separately for each fixed pullback time. -/
theorem project (m : ℕ) : ∃ k : ℕ, ∀ a, Small k a →
    (v.f^[m]) ⁻¹' v.target a ⊆ v.basin ∧
    ∃ i, ∃ s ⊆ v.ref i, v.slide s ((v.f^[m]) ⁻¹' v.source a) := by
  let U : {δ : ℝ // 0 < δ} → Set v.M := fun δ => {w |
    v.ball w δ.val ⊆ v.basin ∧ ∀ a, (v.f^[m]) ⁻¹' v.source a ⊆ v.ball w δ.val →
      ∃ i, ∃ s ⊆ v.ref i, v.slide s ((v.f^[m]) ⁻¹' v.source a)}
  have cov : v.K₁ ⊆ ⋃ δ, interior (U δ) := by
    intro z hz
    obtain ⟨δ,hδ,hproj⟩ := v.projection_germ z hz
    refine mem_iUnion.mpr ⟨⟨δ,hδ⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    change ∀ᶠ w in 𝓝 z, w ∈ U ⟨δ,hδ⟩
    filter_upwards [hproj] with w hw
    exact ⟨hw.1,fun a => hw.2 a m⟩
  have anti : Antitone (fun δ => interior (U δ)) := by
    intro δ ε h
    apply interior_mono
    intro w hw
    have hb : v.ball w δ.val ⊆ v.ball w ε.val :=
      fun _ hx => ⟨hx.1, hx.2.trans_le h⟩
    exact ⟨hb.trans hw.1, fun a ha => hw.2 a (ha.trans hb)⟩
  let : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨δ,hδ⟩ := v.compact₁.elim_directed_cover _ (fun _ => isOpen_interior) cov
    (fun i j => ⟨min i j, anti (min_le_left i j), anti (min_le_right i j)⟩)
  obtain ⟨k,hk⟩ := v.small_source m δ.val δ.property
  refine ⟨k, fun a ha => ?_⟩
  have hw := interior_subset (hδ (v.center_mem a m))
  exact ⟨v.saturated a m ((hk a ha).trans hw.1), hw.2 a (hk a ha)⟩

/-- A uniform upper bound on access times, obtained before passing to
any large-volume limit. -/
theorem bounded_access :
    ∃ L : ℕ, ∀ (i : Fin v.count) (z : v.M), z ∈ v.K →
      ∃ l ≤ L, ∃ s ⊆ (v.f^[l]) ⁻¹' v.ball z 1, v.slide s (v.ref i) := by
  have h : ∀ i, ∃ L : ℕ, ∀ z ∈ v.K,
      ∃ l ≤ L, ∃ s ⊆ (v.f^[l]) ⁻¹' v.ball z 1, v.slide s (v.ref i) := by
    intro i
    let U : ℕ → Set v.M := fun l =>
      {w | ∃ s ⊆ (v.f^[l]) ⁻¹' v.ball w 1, v.slide s (v.ref i)}
    have cov : v.K ⊆ ⋃ l, interior (U l) := by
      intro z hz
      obtain ⟨l, hl⟩ := v.access i z hz
      exact mem_iUnion.mpr ⟨l, mem_interior_iff_mem_nhds.mpr hl⟩
    obtain ⟨t, ht⟩ := v.compact.elim_finite_subcover _ (fun _ => isOpen_interior) cov
    refine ⟨t.sup id, fun z hz => ?_⟩
    obtain ⟨l, hlt, hl⟩ := mem_iUnion₂.mp (ht hz)
    exact ⟨l, Finset.le_sup (f := id) hlt, interior_subset hl⟩
  choose L hL using h
  refine ⟨Finset.univ.sup L, fun i z hz => ?_⟩
  obtain ⟨l, hl, hs⟩ := hL i z hz
  exact ⟨l, hl.trans (Finset.le_sup (Finset.mem_univ i)), hs⟩

theorem shift (z : v.M) {l L : ℕ} (hl : l ≤ L) (n : ℕ) :
    v.V (v.ball z 1) (l+n) ≤ v.H ^ L * v.V (v.ball z 1) n := by
  have hH : 0 ≤ v.H := zero_le_one.trans v.H_ge
  have h : ∀ j : ℕ, v.V (v.ball z 1) (j+n) ≤ v.H ^ j * v.V (v.ball z 1) n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (v.step z (j+n)).trans (mul_le_mul_of_nonneg_left ih hH)
  exact (h l).trans <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v.H_ge hl)
    measureReal_nonneg

/-- Lemma 3.1 in an eventual form sufficient for packing. The constant
is common to all reference disks and all eligible unit balls. The time
from which comparison holds can depend on both. -/
theorem comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin v.count) (z : v.M), z ∈ v.K →
      ∀ᶠ n in atTop, v.V (v.ref i) n ≤ C * v.V (v.ball z 1) n := by
  obtain ⟨L, hL⟩ := v.bounded_access
  have hH : 0 < v.H := zero_lt_one.trans_le v.H_ge
  refine ⟨2 * v.H ^ L, by positivity, fun i z hz => ?_⟩
  obtain ⟨l, hl, s, hs, hslide⟩ := hL i z hz
  filter_upwards [v.area _ _ hslide 1 one_pos] with n hn
  have ht : v.V s n ≤ v.V ((v.f^[l]) ⁻¹' v.ball z 1) n := by
    refine measureReal_mono (Set.preimage_mono hs) ?_
    rw [← Set.preimage_comp, ← Function.iterate_add]
    exact v.unit_finite z _
  rw [v.pullback] at ht
  rw [mul_assoc]
  rw [one_add_one_eq_two] at hn
  exact hn.trans <| mul_le_mul_of_nonneg_left (ht.trans (v.shift z hl n)) (by positivity)

/-- At a fixed pullback time, the original slide and the reversed
projection each cost at most a factor two eventually. -/
theorem target_bound (m : ℕ) :
    ∃ k : ℕ, ∀ a, Small k a →
      (v.f^[m]) ⁻¹' v.target a ⊆ v.basin ∧ ∃ i, ∀ᶠ n in atTop,
        v.V ((v.f^[m]) ⁻¹' v.target a) n ≤ 4 * v.V (v.ref i) n := by
  obtain ⟨k, h⟩ := v.project m
  refine ⟨k, fun a ha => ?_⟩
  obtain ⟨hsub, i, s, hs, hp⟩ := h a ha
  refine ⟨hsub, i, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (v.area _ _ (v.original a) 1 one_pos)
  filter_upwards [eventually_ge_atTop N, v.area _ _ hp 1 one_pos] with n hn harea
  have h₁ := hN (m+n) (hn.trans (Nat.le_add_left _ _))
  have h₂ : v.V s n ≤ v.V (v.ref i) n :=
    measureReal_mono (Set.preimage_mono hs) (v.ref_finite i n)
  change v.V ((v.f^[m]) ⁻¹' v.source a) n ≤ (1+1) * v.V s n at harea
  rw [v.pullback] at harea ⊢
  change v.V (v.target a) (m+n) ≤ (1+1) * v.V (v.source a) (m+n) at h₁
  linarith only [h₁, h₂, harea]

/-- Unit balls with centers at successive distances `2i`. Their directions
on the leaf may vary, since radial distance alone separates the balls. -/
theorem packing (z : v.M) (p : ℕ) :
    ∃ b : Fin p → v.M, (∀ i, v.ball (b i) 1 ⊆ v.ball z (2*p+1)) ∧
      Pairwise (fun i j => Disjoint (v.ball (b i) 1) (v.ball (b j) 1)) := by
  choose b hleaf hd using fun i : Fin p => v.radial z (2 * (i.val : ℝ)) (by positivity)
  have strip (i : Fin p) {x} (hx : x ∈ v.ball (b i) 1) :
      |v.d z x - 2 * (i.val : ℝ)| < 1 := by
    rw [← hd i]
    exact (v.triangle _ _ _ (hleaf i) hx.1).trans_lt hx.2
  refine ⟨b, ?_, ?_⟩
  · intro i x hx
    refine ⟨v.trans (hleaf i) hx.1, ?_⟩
    have hi : (i.val : ℝ) < (p : ℝ) := by exact_mod_cast i.isLt
    linarith only [hi, (abs_lt.mp (strip i hx)).2]
  · have sep (i j : Fin p) (hij : i < j) : Disjoint (v.ball (b i) 1) (v.ball (b j) 1) := by
      refine Set.disjoint_left.mpr ?_
      intro x hi hj
      have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      linarith only [h, (abs_lt.mp (strip i hi)).2, (abs_lt.mp (strip j hj)).1]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (sep i j) (fun h => (sep j i h).symm)

/-- Finite additivity applies after pullback. No uniform threshold for the
area estimates over all centers is involved. -/
theorem sum_le {p : ℕ} {b : Fin p → v.M} {s : Set v.M}
    (hs : ∀ n, v.μ ((v.f^[n]) ⁻¹' s) ≠ ∞) (hsub : ∀ i, v.ball (b i) 1 ⊆ s)
    (hdis : Pairwise (fun i j => Disjoint (v.ball (b i) 1) (v.ball (b j) 1))) (n : ℕ) :
    ∑ i, v.V (v.ball (b i) 1) n ≤ v.V s n := by
  let t : Fin p → Set v.M := fun i => (v.f^[n]) ⁻¹' v.ball (b i) 1
  have ht : Pairwise (Disjoint on t) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdis hij) hi hj
  have hm (i) : MeasurableSet (t i) := (v.measurable.iterate n) (v.unit_meas (b i))
  have hf (i) : v.μ (t i) ≠ ∞ := v.unit_finite _ _
  have hu : ⋃ i, t i ⊆ (v.f^[n]) ⁻¹' s := iUnion_subset fun i => preimage_mono (hsub i)
  exact (measureReal_iUnion_fintype ht hm hf).symm.trans_le (measureReal_mono hu (hs n))

/-- Uniform bound for the number of disjoint unit balls simultaneously
covered by the pulled-back target of a sufficiently small slide. -/
theorem packing_bound :
    ∃ A : ℝ, ∀ m : ℕ, ∃ k : ℕ, ∀ a, Small k a →
      ∀ (p : ℕ) (b : Fin p → v.M),
        (∀ j, v.ball (b j) 1 ⊆ (v.f^[m]) ⁻¹' v.target a) →
        Pairwise (fun j l => Disjoint (v.ball (b j) 1) (v.ball (b l) 1)) →
        (p : ℝ) ≤ A := by
  obtain ⟨C, hC, hc⟩ := v.comparison
  refine ⟨C * 4, fun m => ?_⟩
  obtain ⟨k, hk⟩ := v.target_bound m
  refine ⟨k, fun a ha p b hsub hdis => ?_⟩
  obtain ⟨hb, i, hi⟩ := hk a ha
  have hballs : ∀ᶠ n in atTop, ∀ j, v.V (v.ref i) n ≤ C * v.V (v.ball (b j) 1) n :=
    eventually_all.mpr fun j => hc i _ (v.centers _ ((hsub j).trans hb))
  obtain ⟨n, h₁, h₂⟩ := (hi.and hballs).exists
  have hfin : ∀ j, v.μ ((v.f^[j]) ⁻¹' ((v.f^[m]) ⁻¹' v.target a)) ≠ ∞ := by
    intro j
    rw [← Set.preimage_comp, ← Function.iterate_add]
    exact v.target_finite _ _
  apply le_of_mul_le_mul_right _ (v.ref_pos i n)
  calc
    (p : ℝ) * v.V (v.ref i) n = ∑ _ : Fin p, v.V (v.ref i) n := by simp
    _ ≤ ∑ j, C * v.V (v.ball (b j) 1) n := Finset.sum_le_sum fun j _ => h₂ j
    _ = C * ∑ j, v.V (v.ball (b j) 1) n := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (4 * v.V (v.ref i) n) :=
      mul_le_mul_of_nonneg_left ((v.sum_le hfin hsub hdis n).trans h₁) hC.le
    _ = C * 4 * v.V (v.ref i) n := (mul_assoc _ _ _).symm

include v in
/-- Proposition 3.2. Choose a pullback time independent of the slide,
then choose the source scale at that time. -/
theorem forbidden : ∃ k : ℕ, ∀ a : α, Small k a → ¬ Covers a := by
  obtain ⟨A, hA⟩ := v.packing_bound
  obtain ⟨p, hp⟩ := exists_nat_gt A
  have h₀ : Tendsto (fun m : ℕ => v.θ ^ m * (2 * (p : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one v.θ_nonneg v.θ_lt).mul_const
      (2 * (p : ℝ) + 1)
  obtain ⟨m, hm⟩ := (h₀.eventually (gt_mem_nhds v.ρ_pos)).exists
  obtain ⟨k, hk⟩ := hA m
  refine ⟨k, fun a hs ha => ?_⟩
  obtain ⟨z, hz⟩ := v.covered a ha
  obtain ⟨w, hw⟩ := v.onto.iterate m z
  have hsub : v.ball w (2 * p + 1) ⊆ (v.f^[m]) ⁻¹' v.target a := by
    intro x hx
    obtain ⟨hl, hdist⟩ := v.contraction w x hx.1 m
    rw [hw] at hl hdist
    apply hz
    exact ⟨hl, (hdist.trans
      (mul_le_mul_of_nonneg_left hx.2.le (pow_nonneg v.θ_nonneg _))).trans_lt hm⟩
  obtain ⟨b, hb, hd⟩ := v.packing w p
  exact (hk a hs p b (fun i => (hb i).trans hsub) hd).not_gt hp

end BackwardVolume
end OneSided
