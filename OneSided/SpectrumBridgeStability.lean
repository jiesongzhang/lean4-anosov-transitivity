module

public import OneSided.SpectrumBridge

/-!
# Contracting orbits force strict spectral contraction

The conjugacy gives topological contraction first. Applying it to two
real vectors from a complex eigenvector recovers both components of the
complex powers, even if the root is not real.
-/

@[expose] public section

open Function Filter Topology MeasureTheory

namespace OneSided.SpectrumBridge

variable {d : ℕ} {σ : Fin d → ℂ}

theorem RealAction.stable (A : RealAction d) (hr : A.Roots σ)
    (h : ∀ v, Tendsto (fun n : ℕ => A^[n] v) atTop (𝓝 0)) (i : Fin d) :
    ‖σ i‖ < 1 := by
  obtain ⟨z,hz⟩ := (A.eigenvalue hr i).exists_hasEigenvector
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz.2 (funext he)
  have ht (c : ℂ) : Tendsto (fun n : ℕ => ((σ i ^ n) * (c * z k)).re) atTop (𝓝 0) := by
    let w := c • z
    let v := fun j => (w j).re
    have hw : A.matrix.toLin' w = σ i • w := by
      unfold w
      rw [map_smul,hz.apply_eq_smul,smul_comm]
    have he (n : ℕ) : A^[n] v = fun j => ((σ i ^ n • w) j).re := by
      induction n with
      | zero => simp [v]
      | succ n ih =>
        rw [iterate_succ_apply',ih,A.real_part,map_smul,hw,smul_smul (σ i ^ n) (σ i) w,pow_succ]
    have hu := (tendsto_pi_nhds.mp (h v)) k
    simp only [he] at hu
    exact hu
  have hx : Tendsto (fun n : ℕ => (σ i ^ n).re) atTop (𝓝 0) := by
    simpa only [inv_mul_cancel₀ hk,mul_one] using ht (z k)⁻¹
  have hy : Tendsto (fun n : ℕ => (σ i ^ n).im) atTop (𝓝 0) := by
    simpa [mul_assoc,inv_mul_cancel₀ hk,Complex.mul_re] using ht (-Complex.I * (z k)⁻¹)
  have hu := ((Complex.continuous_ofReal.tendsto 0).comp hx).add
    (((Complex.continuous_ofReal.tendsto 0).comp hy).mul_const Complex.I)
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  simpa only [comp_def,Complex.re_add_im,Complex.ofReal_zero,zero_mul,add_zero] using hu

variable {S : Type*} [Group S] [MetricSpace S] [MeasurableSpace S]
    {L : S ≃* S} {μ : Measure S} (J : LogChart L μ σ)

include J in
/-- Strict contraction of the roots follows from convergence of all orbits. -/
theorem LogChart.stable (h : ∀ w, Tendsto (fun n : ℕ => L^[n] w) atTop (𝓝 1)) :
    ∀ i, ‖σ i‖ < 1 := by
  apply J.A.stable J.roots
  intro v
  have h₀ : J.Exp 0 = 1 := by simpa using J.powers 0 0
  have hu := (J.Exp.symm.continuous.tendsto 1).comp (h (J.Exp v))
  rw [← h₀,J.Exp.symm_apply_apply] at hu
  simpa only [comp_def,← J.linearizes.iterate_right _ _,J.Exp.symm_apply_apply] using hu

end OneSided.SpectrumBridge
