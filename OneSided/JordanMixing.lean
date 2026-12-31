module

public import OneSided.JordanEigen
public import OneSided.JordanTorus
public import OneSided.Spectral

/-!
# Mixing by joining two lifted orbit segments

At an intermediate time choose a bounded representative of the difference
between the forward image of one point and the backward image of the other.
The unstable part is small after transport to the initial time, and the
stable part is small after transport to the final time. Compactness of
the quotient supplies the common bound.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Filter Topology Set Metric

section Linear
variable {W T : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace T] [CompactSpace T]
    {S U : Submodule ℝ W} {π : W → T}

/-- Uniformly bounded representatives with both components controlled. -/
theorem bounded_reps (ho : IsOpenMap π) (hp : Surjective π) (hs : IsCompl S U) :
    ∃ R : ℝ, ∀ y : T, ∃ s ∈ S, ∃ u ∈ U, ‖s‖ ≤ R ∧ ‖u‖ ≤ R ∧ π (s + u) = y := by
  let e := (S.prodEquivOfIsCompl U hs).toContinuousLinearEquiv
  let A (r : ℝ) := (π ∘ e) '' ball 0 r
  have hop (r : ℝ) : IsOpen (A r) := (ho.comp e.toHomeomorph.isOpenMap) _ isOpen_ball
  have hcov : univ ⊆ ⋃ r, A r := by
    intro y _
    obtain ⟨p,rfl⟩ := (hp.comp e.surjective) y
    exact mem_iUnion.mpr ⟨‖p‖+1,p,by simp,rfl⟩
  have hm : Monotone A := fun _ _ h => image_mono (ball_subset_ball h)
  obtain ⟨R,hR⟩ := isCompact_univ.elim_directed_cover A hop hcov hm.directed_le
  refine ⟨R,fun y => ?_⟩
  obtain ⟨p,hp,he⟩ := hR (mem_univ y)
  have hb : ‖p‖ ≤ R := (mem_ball_zero_iff.mp hp).le
  exact ⟨p.1,p.1.property,p.2,p.2.property,
    (le_max_left _ _).trans hb,(le_max_right _ _).trans hb,he⟩

variable [AddCommGroup T] {f : T → T} (F : W ≃L[ℝ] W)

theorem mixing_of_split (hc : Continuous π) (ho : IsOpenMap π) (hp : Surjective π)
    (ha : ∀ x y, π (x+y) = π x + π y) (hf : Semiconj π F f) (hs : IsCompl S U)
    {C t : ℝ} (hC : 0 < C) (ht : 0 < t) (ht' : t < 1)
    (hb : ∀ n : ℕ, (∀ z ∈ S, ‖(F^n) z‖ ≤ C*t^n * ‖z‖) ∧
      (∀ z ∈ U, ‖(F^n).symm z‖ ≤ C*t^n * ‖z‖)) :
    Mixing f := by
  have hi (n : ℕ) (z : W) : π ((F^n) z) = f^[n] (π z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',iterate_succ_apply',← ih]
      exact hf _
  let p : W →+ T := AddMonoidHom.mk' π ha
  obtain ⟨R,hR⟩ := bounded_reps ho hp hs
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul C).mul_const R
  rw [mul_zero,zero_mul] at hl
  rintro A B hA ⟨x,hx⟩ hB ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := hp x
  obtain ⟨y,rfl⟩ := hp y
  have opA : IsOpen ((fun z => π (x+z)) ⁻¹' A) :=
    hA.preimage (hc.comp (continuous_const.add continuous_id))
  have opB : IsOpen ((fun z => π (y-z)) ⁻¹' B) :=
    hB.preimage (hc.comp (continuous_const.sub continuous_id))
  obtain ⟨ε,hε,hε'⟩ := isOpen_iff.mp opA 0 (by simpa using hx)
  obtain ⟨δ,hδ,hδ'⟩ := isOpen_iff.mp opB 0 (by simpa using hy)
  obtain ⟨a,ha'⟩ := (hl.eventually_lt_const hε).exists
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 (hl.eventually_lt_const hδ)
  filter_upwards [eventually_ge_atTop (a+b₀)] with n hn
  let b := n-a
  obtain ⟨s,hS,u,hU,hRs,hRu,he⟩ := hR (π ((F^b).symm y) - π ((F^a) x))
  let z := x + (F^a).symm u
  have hmid : π ((F^a) z) = π ((F^b).symm y - s) := by
    change p ((F^a) (x + (F^a).symm u)) = p ((F^b).symm y - s)
    change p (s+u) = p ((F^b).symm y) - p ((F^a) x) at he
    rw [map_add] at he
    rw [map_add,ContinuousLinearEquiv.apply_symm_apply,map_add,map_sub]
    rw [eq_sub_iff_add_eq.mp he |>.symm]
    abel
  refine ⟨π z,hε' (mem_ball_zero_iff.mpr ?_),?_⟩
  · exact lt_of_le_of_lt (((hb a).2 _ hU).trans
      (mul_le_mul_of_nonneg_left hRu (by positivity))) ha'
  · rw [show n = b+a by omega,iterate_add_apply,← hi,hmid,← hi,map_sub,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hδ' (mem_ball_zero_iff.mpr (lt_of_le_of_lt (((hb b).1 _ hS).trans
      (mul_le_mul_of_nonneg_left hRs (by positivity))) (hb₀ b (by omega))))

end Linear

namespace Spectrum
variable {A : SL} (D : Spectrum A)

include D in
theorem mixing : Mixing (toral A) := by
  obtain ⟨K,t,hK,ht,ht',hb⟩ := D.bounds
  apply mixing_of_split _ q_local.continuous q_local.isOpenMap q_surjective q_add
    (semiconj A) D.split hK ht ht'
  intro n
  refine ⟨(hb n).1,fun z hz => ?_⟩
  rw [← maps_axis (linear A) (inv_pos.mpr D.pos) D.unstable n] at hz
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hz
  change (lift (linear A) ^ n) x = z at he
  rw [← he,ContinuousLinearEquiv.symm_apply_apply]
  exact (hb n).2 x hx

end Spectrum
end OneSided.Jordan
