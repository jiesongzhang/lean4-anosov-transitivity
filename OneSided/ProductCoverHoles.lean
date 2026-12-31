module

public import OneSided.StablePartners
public import OneSided.SlideConstruction
public import OneSided.SlidePrefix
public import OneSided.LocalHolonomy
public import OneSided.DirectMixing

/-!
# Holes for small slides on the whole manifold

Once mixing is available, one common time sends a point near any first
center near any second center. A local rectangle corrects the second
endpoint onto its desired stable leaf. This gives the backward-volume
comparison for every pair of centers. Packing disjoint unit disks
then gives the missing-ball estimate with no repeller, no exceptional
set and no assumption on the original track length.
-/

@[expose] public section

open Function Filter Set Metric Topology MeasureTheory
open scoped ENNReal
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm}

/-- The finite subcover is taken before the return time. -/
theorem simultaneous_hits (hm : Mixing g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x z : M, ∃ w : M, dist w x < ε ∧ dist (g^[n] w) z < ε := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => ball x (ε/2)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos he)⟩)
  have hc (x : M) : ∃ i : s, x ∈ ball (i : M) (ε/2) := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i j : s, ∃ w ∈ ball (i : M) (ε/2),
      g^[n] w ∈ ball (j : M) (ε/2) := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => hm _ _ isOpen_ball (nonempty_ball.mpr (half_pos he))
      isOpen_ball (nonempty_ball.mpr (half_pos he))
  filter_upwards [hev] with n hn
  intro x z
  obtain ⟨i,hi⟩ := hc x
  obtain ⟨j,hj⟩ := hc z
  obtain ⟨w,hw,hg⟩ := hn i j
  exact ⟨w,(dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hi)).trans_eq (add_halves _)),
    (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (mem_ball.mp hg) (mem_ball.mp hj)).trans_eq (add_halves _))⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem common_time (A : PathAtlas g) (U : PathAtlas g.symm)
    (hs : Dynamics.HasTwoSidedShadowing g) (hm : Mixing g) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ ∀ x z : M, ∃ s ⊆ (g^[n]) ⁻¹' A.disk z 1,
      DiskSlide A U s (A.disk x δ) := by
  obtain ⟨ε,r,δ,he,_,hr,hd,hslide⟩ := A.nearby_slide U hs zero_lt_one
  obtain ⟨B,hB⟩ := LocalRectangle.exists_small A U hs
    (lt_min (half_pos he) (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨n,hit,hn⟩ := ((simultaneous_hits hm (lt_min (half_pos he) B.pos)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).eventually_lt_const
      (show (0 : ℝ) < 1/2 by norm_num))).exists
  refine ⟨δ,n,hd,fun x z => ?_⟩
  obtain ⟨w,hw,hz⟩ := hit x z
  let q := B.meet z (g^[n] w)
  let y := g.symm^[n] q
  obtain ⟨ha,hu⟩ := B.spec z (g^[n] w) ((dist_comm _ _).le.trans (lt_min_iff.mp hz).2.le)
  have hy : dist w y ≤ B.r := by
    have h := (U.push_le n hu).lower
    rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n] at h
  have hxy : dist y x < ε := (dist_triangle _ w _).trans_lt
    ((add_lt_add (((dist_comm y w).le.trans hy).trans_lt (lt_min_iff.mp hB).1)
      (lt_min_iff.mp hw).1).trans_eq (add_halves ε))
  refine ⟨A.disk y r,fun u h => ?_,hslide y x hxy⟩
  have hu' : u ∈ A.disk y r := h
  have ha' : Reach g A.θ B.r z (g^[n] y) := by
    rw [show g^[n] y = q from (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n q]
    exact ha
  have h' := (A.push_reach n (A.realizes hu'.1))
  have hj := ha'.join h' A.nonneg ha'.nonneg h'.nonneg
  refine ⟨A.asymptotic hj, (A.leafDist_le hj).trans_lt ?_⟩
  have hsmall := mul_le_of_le_one_right (pow_nonneg A.nonneg n) (hu'.2.le.trans hr)
  linarith only [hsmall,hn,(lt_min_iff.mp hB).2]

variable {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)

include D in
theorem finite_mass (z : M) (r : ℝ) (n : ℕ) :
    μ ((g^[n]) ⁻¹' A.disk z r) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (D.finite_disk z r)) (D.pull_iterate_bound n (A.measurableSet_leafBall z r))

include D J in
/-- Uniform factor two after a time depending on the individual slide. -/
theorem slide_mass {x : M} {r : ℝ} {s t : Set M}
    (h : DiskSlide A U s t) (hsub : s ⊆ A.disk x r) :
    ∀ᶠ n : ℕ in atTop, backwardMass g μ t n ≤ 2 * backwardMass g μ s n := by
  obtain ⟨_,τ,R,F,_,ht,hc,hJ⟩ := J.atlasSlide D h
  obtain ⟨δ,hd,hl⟩ := hJ 1 zero_lt_one
  have hp : Tendsto (fun n : ℕ => U.θ^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const R
  filter_upwards [hp.eventually_lt_const hd] with n hn
  apply (hc n).bound (ne_top_of_le_ne_top (finite_mass D x r n)
    (measure_mono (preimage_mono hsub))) (by positivity)
  intro w hw
  obtain ⟨hh,hR⟩ := ht (g^[n] w) hw
  have hb := (U.iterate_dist_bound le_rfl hh n).2.trans
    (mul_le_mul_of_nonneg_left hR (pow_nonneg U.nonneg n))
  rw [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n w] at hb
  simpa only [one_add_one_eq_two] using hl n w hw (hb.trans_lt hn)

include D in
theorem shift_mass (z : M) (k n : ℕ) :
    backwardMass g μ (A.disk z 1) (k+n) ≤ D.H ^ k * backwardMass g μ (A.disk z 1) n := by
  have h := D.pull_iterate_bound k
    ((A.measurableSet_leafBall z 1).preimage (g.continuous.iterate n).measurable)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (finite_mass D z 1 n)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (zero_le_one.trans D.H_ge)] at hh
  rw [backwardMass,add_comm,iterate_add,preimage_comp]
  exact hh

include D J in
theorem comparison (hs : Dynamics.HasTwoSidedShadowing g) (hm : Mixing g) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x z : M, ∀ᶠ n in atTop,
      backwardMass g μ (A.disk x δ) n ≤ C * backwardMass g μ (A.disk z 1) n := by
  obtain ⟨δ,k,hδ,ht⟩ := common_time A U hs hm
  have hH := zero_lt_one.trans_le D.H_ge
  refine ⟨δ,2 * D.H ^ k,hδ,by positivity,fun x z => ?_⟩
  obtain ⟨s,hsub,h⟩ := ht x z
  have sub : s ⊆ A.disk (g.symm^[k] z) (A.H^k * 1) := by
    intro w hw
    have hb := A.backward_disk k (show g^[k] w ∈ A.disk z 1 from hsub hw)
    rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate k] at hb
  filter_upwards [slide_mass D J h sub] with n hn
  have hv : backwardMass g μ s n ≤ backwardMass g μ (A.disk z 1) (k+n) := by
    rw [backwardMass,backwardMass,iterate_add,preimage_comp]
    refine measureReal_mono (preimage_mono hsub) ?_
    rw [← preimage_comp,← iterate_add]
    exact finite_mass D z 1 _
  rw [mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left (hv.trans (shift_mass D z k n)) (by positivity))

variable [ConnectedSpace M] [Nontrivial M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- On the whole manifold every stable leaf admits arbitrary radii. -/
theorem packing (hb : FixedScale A.toOrbitRates U.toOrbitRates) (z : M) (p : ℕ) :
    ∃ b : Fin p → M, (∀ i, A.disk (b i) 1 ⊆ A.disk z (2*p+1)) ∧
      Pairwise (fun i j => Disjoint (A.disk (b i) 1) (A.disk (b j) 1)) := by
  choose b hleaf hd using fun i : Fin p => A.full_radii U hb z (2 * (i.val : ℝ)) (by positivity)
  have strip (i : Fin p) {x} (hx : x ∈ A.disk (b i) 1) :
      |A.leafDist z x - 2 * (i.val : ℝ)| < 1 := by
    rw [← hd i]
    exact (A.triangle _ _ _ (hleaf i) hx.1).trans_lt hx.2
  refine ⟨b, ?_, ?_⟩
  · intro i x hx
    refine ⟨A.trans (hleaf i) hx.1, ?_⟩
    have hi : (i.val : ℝ) < (p : ℝ) := by exact_mod_cast i.isLt
    linarith only [hi, (abs_lt.mp (strip i hx)).2]
  have sep (i j : Fin p) (hij : i < j) : Disjoint (A.disk (b i) 1) (A.disk (b j) 1) := by
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith only [h, (abs_lt.mp (strip i hi)).2, (abs_lt.mp (strip j hj)).1]
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (sep i j) (fun h => (sep j i h).symm)

include D in
omit [ConnectedSpace M] [Nontrivial M] in
theorem sum_mass {p : ℕ} {b : Fin p → M} {z : M} {R : ℝ}
    (hsub : ∀ i, A.disk (b i) 1 ⊆ A.disk z R)
    (hdis : Pairwise (fun i j => Disjoint (A.disk (b i) 1) (A.disk (b j) 1))) (n : ℕ) :
    ∑ i, backwardMass g μ (A.disk (b i) 1) n ≤ backwardMass g μ (A.disk z R) n := by
  let t : Fin p → Set M := fun i => (g^[n]) ⁻¹' A.disk (b i) 1
  have ht : Pairwise (Disjoint on t) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdis hij) hi hj
  have hm (i) : MeasurableSet (t i) :=
    (g.continuous.iterate n).measurable (A.measurableSet_leafBall (b i) 1)
  have hf (i) : μ (t i) ≠ ∞ := finite_mass D _ _ _
  have hu : ⋃ i, t i ⊆ (g^[n]) ⁻¹' A.disk z R := iUnion_subset fun i => preimage_mono (hsub i)
  exact (measureReal_iUnion_fintype ht hm hf).symm.trans_le (measureReal_mono hu (finite_mass D _ _ _))

include D J in
/-- Inradius obstruction on the entire manifold, uniform over all
slides with a bounded (but arbitrarily large) track bound. -/
theorem holes (hb : FixedScale A.toOrbitRates U.toOrbitRates) (hm : Mixing g)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x z : M, ∀ s ⊆ A.disk x r, ¬ DiskSlide A U s (A.disk z ρ) := by
  obtain ⟨δ,C,hδ,hC,hcomp⟩ := comparison D J hb.shadowing hm
  obtain ⟨p,hp⟩ := exists_nat_gt (C * 2)
  let R := 2 * (p : ℝ) + 1
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const R
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const hρ).exists
  have hH := pow_pos (zero_lt_one.trans_le A.H_ge) m
  refine ⟨δ / A.H^m,div_pos hδ hH,?_⟩
  intro x z s hsub hslide
  let w := g.symm^[m] z
  let y := g.symm^[m] x
  have src : (g^[m]) ⁻¹' s ⊆ A.disk y δ := by
    intro u hu
    have hs := A.backward_disk m (hsub hu)
    rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m,
      mul_div_cancel₀ _ hH.ne'] at hs
  have dst : A.disk w R ⊆ (g^[m]) ⁻¹' A.disk z ρ := by
    intro u hu
    obtain ⟨hw,hb⟩ := A.iterate_dist_bound le_rfl hu.1 m
    rw [show g^[m] w = z from (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate m z]
      at hw hb
    exact ⟨hw,(hb.trans (mul_le_mul_of_nonneg_left hu.2.le (pow_nonneg A.nonneg m))).trans_lt hm⟩
  obtain ⟨b,hb',hdis⟩ := packing hb w p
  have hall : ∀ᶠ n in atTop, ∀ i, backwardMass g μ (A.disk y δ) n ≤
      C * backwardMass g μ (A.disk (b i) 1) n := eventually_all.mpr fun i => hcomp y _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slide_mass D J hslide hsub)
  obtain ⟨n,hn,hall⟩ := ((eventually_ge_atTop N).and hall).exists
  have hvol := hN (m+n) (hn.trans (Nat.le_add_left _ _))
  have h1 : backwardMass g μ (A.disk w R) n ≤ backwardMass g μ (A.disk z ρ) (m+n) := by
    apply measureReal_mono _ (finite_mass D _ _ _)
    rw [iterate_add,preimage_comp]
    exact preimage_mono dst
  have h2 : backwardMass g μ s (m+n) ≤ backwardMass g μ (A.disk y δ) n := by
    rw [backwardMass,iterate_add,preimage_comp]
    exact measureReal_mono (preimage_mono src) (finite_mass D _ _ _)
  apply hp.not_ge
  apply le_of_mul_le_mul_right _ (D.positive_pullback y hδ n)
  calc
    (p : ℝ) * backwardMass g μ (A.disk y δ) n =
        ∑ _ : Fin p, backwardMass g μ (A.disk y δ) n := by simp
    _ ≤ ∑ i, C * backwardMass g μ (A.disk (b i) 1) n := Finset.sum_le_sum fun i _ => hall i
    _ = C * ∑ i, backwardMass g μ (A.disk (b i) 1) n := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * backwardMass g μ (A.disk y δ) n) :=
      mul_le_mul_of_nonneg_left ((sum_mass D hb' hdis n).trans
        (h1.trans (hvol.trans (mul_le_mul_of_nonneg_left h2 (by positivity))))) hC.le
    _ = C * 2 * backwardMass g μ (A.disk y δ) n := (mul_assoc _ _ _).symm

end OneSided.ProductCover
