module

public import OneSided.UnstableRegularJet

/-!
# Closing strict linear approximations under limits
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W E B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s t : W × W → E} {x : W} {A D : W →L[ℝ] E} {r q : ℝ}

theorem Fits.enlarge (h : Fits s x A r) (hd : r + ‖A-D‖ ≤ q) : Fits s x D q := by
  filter_upwards [h] with p hp
  have he : s p - D (p.1-p.2) = s p - A (p.1-p.2) + (A-D) (p.1-p.2) := by
    rw [sub_apply]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add hp ((A-D).le_opNorm _)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

theorem exists_jet [CompleteSpace E] (h : ∀ r > (0 : ℝ), ∃ A, Fits s x A r) :
    ∃ A, Jet s x A := by
  let d : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose A hA using fun n => h _ (hd n)
  have hc : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (half_pos hε))
    refine ⟨N,?_⟩
    intro a ha b hb
    rw [dist_eq_norm]
    exact ((hA a).diff (hA b) (hd a).le (hd b).le).trans_lt
      ((add_lt_add (hN _ ha) (hN _ hb)).trans_eq (add_halves ε))
  obtain ⟨D,hD⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨D,fun ε hε => ?_⟩
  have hl := ht.add (hD.sub (tendsto_const_nhds (x := D))).norm
  rw [sub_self,norm_zero,add_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const hε).exists
  exact (hA n).enlarge hn.le

theorem contDiffAt_of_jet {f : W → E}
    (h : ∀ᶠ y in 𝓝 x, ∃ A, Jet (delta f) y A) : ContDiffAt ℝ 1 f x := by
  have hj : ∀ᶠ y in 𝓝 x, Jet (delta f) y (fderiv ℝ f y) := by
    filter_upwards [h] with y hy
    obtain ⟨A,hA⟩ := hy
    rw [(jet_delta.mp hA).hasFDerivAt.fderiv]
    exact hA
  obtain ⟨u,hu,uo,xu⟩ := eventually_nhds_iff.mp hj
  refine contDiffAt_one_iff.mpr ⟨fderiv ℝ f,u,uo.mem_nhds xu,?_,
    fun y hy => (jet_delta.mp (hu y hy)).hasFDerivAt⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have h₁ : 0 < ε/3 := by positivity
  have h₂ := (continuous_id.prodMk continuous_id).tendsto y
  filter_upwards [uo.eventually_mem hy,
    h₂.eventually (eventually_eventually_nhds.mpr (hu y hy _ h₁))] with z hz hv
  rw [dist_eq_norm]
  exact ((hu z hz _ h₁).diff hv h₁.le h₁.le).trans_lt (by linarith)

end OneSided.UnstableRegular
