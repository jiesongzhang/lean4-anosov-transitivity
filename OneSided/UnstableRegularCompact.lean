module

public import OneSided.UnstableRegularApprox
public import OneSided.UnstableRegularStep

/-!
# The invariant-section estimate in finitely many charts

Away from the diagonal compactness supplies a coarse comparison. Near
it, a uniform contraction first removes the additive error in a
Lipschitz estimate and then removes the error in a first-order one.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W E B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s t : W × W → E} {x : W} {A D : W →L[ℝ] E} {r q : ℝ}
variable {ι : Type} [Finite ι] {K : ι → Set W} {S : ι → W × W → E}

structure Atlas (K : ι → Set W) (S : ι → W × W → E) : Prop where
  compact : ∀ i, IsCompact (K i)
  cont : ∀ i, ∀ p ∈ (K i ×ˢ K i), ContinuousAt (S i) p
  step : ∀ i, ∀ x ∈ K i, ∃ (j : ι) (R : Step (S i) (S j) x), R.g x ∈ interior (K j)

omit [Finite ι] in
theorem uniform_bound {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (P : ℝ → X → Prop)
    (h : ∀ x ∈ K, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ B ≥ C, P B y) :
    ∀ᶠ B in atTop, ∀ y ∈ K, P B y := by
  have hu : {t : ℝ × X | P t.1 t.2} ∈ (atTop : Filter ℝ) ×ˢ 𝓝ˢ K := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨C,hC⟩ := h x hx
    exact mem_of_superset (prod_mem_prod (eventually_ge_atTop C) hC) (fun t ht => ht.2 t.1 ht.1)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hu
  exact mem_of_superset hs fun B hB y hy => hst (show (B,y) ∈ s ×ˢ t from
    ⟨hB,subset_of_mem_nhdsSet ht hy⟩)

namespace Atlas
variable (h : Atlas K S)
include h

theorem bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ p ∈ K i ×ˢ K i, ‖S i p‖ ≤ B := by
  have ht : ∀ᶠ B in (atTop : Filter ℝ), ∀ i, ∀ p ∈ K i ×ˢ K i, ‖S i p‖ ≤ B := by
    apply eventually_all.mpr
    intro i
    apply uniform_bound ((h.compact i).prod (h.compact i))
    intro p hp
    refine ⟨‖S i p‖+1,?_⟩
    filter_upwards [(h.cont i p hp).norm.eventually (gt_mem_nhds (lt_add_one _))] with t ht B hB
    exact ht.le.trans hB
  exact ((eventually_ge_atTop 0).and ht).exists

def Control (K : ι → Set W) (S : ι → W × W → E) (C z : ℝ) :=
  ∀ i, ∀ t ∈ K i ×ˢ K i, ‖S i t‖ ≤ C * ‖t.1-t.2‖ + z

theorem halves : ∃ C : ℝ, 0 < C ∧ ∀ z ≥ 0, Control K S C z → Control K S C (z/2) := by
  let P (i : ι) (C : ℝ) (t : W × W) := ∀ z ≥ 0, Control K S C z →
    ‖S i t‖ ≤ C*‖t.1-t.2‖ + z/2
  have ht : ∀ᶠ C in (atTop : Filter ℝ), ∀ i, ∀ p ∈ K i ×ˢ K i, P i C p := by
    apply eventually_all.mpr
    intro i
    apply uniform_bound ((h.compact i).prod (h.compact i)) (P i)
    rintro ⟨x,y⟩ hp
    by_cases e : x = y
    · subst y
      obtain ⟨j,R,hr⟩ := h.step i x hp.1
      have hR := R.continuous.eventually (mem_interior_iff_mem_nhds.mp hr : ∀ᶠ z in 𝓝 (R.g x), z ∈ K j)
      refine ⟨2*(‖R.Du‖+1),?_⟩
      filter_upwards [R.shrink,prod_mem_nhds hR hR] with p hu hm C hC z hz hb
      exact hu C z hC hz (hb j (R.g p.1,R.g p.2) hm)
    · let C := (‖S i (x,y)‖+1)/‖x-y‖
      have he : ‖S i (x,y)‖ < C * ‖x-y‖ := by
        unfold C
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))]
        exact lt_add_one _
      have hu : ∀ᶠ p in 𝓝 (x,y), ‖S i p‖ < C * ‖p.1-p.2‖ :=
        (h.cont _ _ hp).norm.eventually_lt
          (continuousAt_const.mul (continuousAt_fst.sub continuousAt_snd).norm) he
      refine ⟨C,?_⟩
      filter_upwards [hu] with p hu B hB z hz _
      exact hu.le.trans ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity)))
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop 0).and ht).exists
  exact ⟨C,hC,fun z hz hb i p hp => h i p hp z hz hb⟩

theorem initial : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ interior (K i), Fits (S i) x 0 C := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  obtain ⟨C,hC,hc⟩ := h.halves
  have hiter (n : ℕ) : Control K S C ((1/2)^n*B) := by
    induction n with
    | zero =>
      intro i p hp
      rw [pow_zero,one_mul]
      exact (hb i p hp).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      rw [show (1/2:ℝ)^(n+1)*B = ((1/2)^n*B)/2 by ring]
      exact hc _ (by positivity) ih
  have hzero : Control K S C 0 := by
    intro i p hp
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).mul_const B
    rw [zero_mul] at hl
    exact ge_of_tendsto (hl.const_add _) (Eventually.of_forall fun n => hiter n i p hp)
  refine ⟨C,hC,fun i x hx => ?_⟩
  have hn := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [prod_mem_nhds hn hn] with p hp
  simpa using hzero i p hp

theorem differentiable [CompleteSpace E] (i : ι) {x : W} (hx : x ∈ interior (K i)) :
    ∃ A, Jet (S i) x A := by
  obtain ⟨C,hC,hc⟩ := h.initial
  have hi (n : ℕ) (j : ι) (y : W) (hy : y ∈ interior (K j)) :
      ∃ A, Fits (S j) y A ((3/4)^n * C) := by
    induction n generalizing j y with
    | zero => exact ⟨0,by simpa using hc j y hy⟩
    | succ n ih =>
      obtain ⟨k,R,hr⟩ := h.step j y (interior_subset hy)
      obtain ⟨A,hA⟩ := ih k _ hr
      rw [pow_succ',mul_assoc]
      exact R.improve (by positivity) hA
  apply exists_jet
  intro r hr
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num)
    (by norm_num)).mul_const C
  rw [zero_mul] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const hr).exists
  obtain ⟨A,hA⟩ := hi n i x hx
  exact ⟨A,hA.enlarge (by simpa using hn.le)⟩

end Atlas
end OneSided.UnstableRegular
