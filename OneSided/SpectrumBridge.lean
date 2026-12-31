module

public import OneSided.SpectrumBridgeCutoff
public import OneSided.SpectrumBridgeHaar
public import OneSided.ModelRigidity

/-!
# Stable spectrum from the geometry of a lifted conjugacy

The estimates in `ModelComparison` are now conclusions. Inputs are one
lifted leaf with normalized moving frames and the actual cocycle as its
one-step derivative, coarse control of the conjugacy in both directions,
and Haar and exponential coordinates on the model. The ambient
classification producing these data is separate.
-/

@[expose] public section

open MeasureTheory Metric Set Function Real
open scoped ENNReal
namespace OneSided.SpectrumBridge

variable {S : Type*} [Group S] [MetricSpace S] [MeasurableSpace S]
    {L : S ≃* S} {μ : Measure S} {d : ℕ} {σ : Fin d → ℂ}

/-- The listed roots are nonzero because the real action is invertible. -/
theorem LogChart.positive (J : LogChart L μ σ) (i : Fin d) : 0 < ‖σ i‖ := by
  have hd : LinearMap.det (J.A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    J.A.toLinearEquiv.isUnit_det'.ne_zero
  apply lt_of_le_of_ne (norm_nonneg _)
  intro h
  have hz : ∏ j, ‖σ j‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
  exact (abs_ne_zero.mpr hd) ((J.A.det_eq J.roots).trans hz)

namespace LiftedLeaf

variable {M E W : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MetricSpace W] [ProperSpace W]
    [MeasurableSpace W] [BorelSpace W] {f : M → M} {C : Cocycle f E}
    [ProperSpace S] [BorelSpace S] [IsTopologicalGroup S] [IsIsometricSMul S S] [μ.IsHaarMeasure]
    (H : LiftedLeaf C W) (P : W ≃ₜ S) (conj : Semiconj P H.F L)
    (hP : Coarse P) (hQ : Coarse P.symm) (seg : HasSegments S)
    (J : LogChart L μ σ) (hd : Module.finrank ℝ E = d)

include H P conj hP hQ seg J hd

/-- Construct the model comparison with the prescribed slow root.
No energy, translation, support, Jacobian or slow-vector estimate is
assumed. The same argument works for a nonreal slow eigenvalue. -/
theorem comparison (j : Fin d) (hj : ‖σ j‖ < 1) (hmax : ∀ i, ‖σ i‖ ≤ ‖σ j‖) :
    Nonempty (ModelComparison S C.Ks (fun i => log ‖σ i‖⁻¹) (log ‖σ j‖⁻¹)) := by
  have hf : Nonempty ((Fin d → ℝ) ≃L[ℝ] E) := by
    subst d
    exact ⟨(Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv⟩
  obtain ⟨frame⟩ := hf
  let vol : Measure E := Measure.addHaar
  let ν := H.frames.volume vol
  let o := P.symm 1
  let Q := H.disk vol frame hd o
  let U := modelAverage P H.F (H.phi o) ν H.ρ
  let m (n : ℕ) := (Q n).energy ν
  have hσ := J.positive
  have : IsLocallyFiniteMeasure ν := H.volume_locally_finite vol
  have : μ.IsMulRightInvariant := J.right_haar (H.contraction P conj) hσ
  have hd' : 1 ≤ d := hd ▸ Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨r,R,hr,hR,hs⟩ := H.support P conj vol hP
  obtain ⟨w,hw,hslow⟩ := J.slow j (hσ j) hj R
  obtain ⟨A,hA,htrans⟩ := translation (ν := ν) (A := SmoothDisk.meanCost vol frame)
    (D := factor d) (Λ := 9/8) P μ H.seg seg hP hQ hd' H.frames.radius
  have ht (n : ℕ) (u : S) :
      Integrable (fun v => |U n (v * u) - U n v| ^ d) μ ∧
      (∫ v, |U n (v * u) - U n v| ^ d ∂μ) ≤ A * (1 + dist 1 u)^d * (m n).real univ := by
    obtain ⟨hm,_,hb,hpi⟩ := H.estimate vol frame hd o n
    let : IsFiniteMeasure (m n) := hm
    have he : U n = avg P ν H.ρ (Q n).cutoff := H.average_eq P vol frame hd n
    rw [he]
    exact htrans _ (m n) hb hpi u
  refine ⟨{
    positive := log_pos ((one_lt_inv₀ (hσ j)).mpr hj)
    least := fun i => log_le_log (inv_pos.mpr (hσ j)) (inv_anti₀ (hσ i) (hmax i))
    L := L
    measurable := J.continuous.measurable
    μ := μ
    r := r
    R := R
    radii := ⟨hr,hR⟩
    mass := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_ne_top
    jacobian := J.jacobian hσ _ measurableSet_ball
    U := U
    cutoff := hs
    w := w
    far := hw
    slow := hslow
    energy := fun n => (m n).real univ
    E₀ := max 1 (budget vol frame)
    cost_pos := zero_lt_one.trans_le (le_max_left _ _)
    cost := fun n => ?_
    A := A
    constant_pos := hA
    integrable := fun n u => (ht n u).1
    translate := fun n u => (ht n u).2
  }⟩
  have hk : 0 ≤ C.Ks n := zero_le_one.trans
    ((distortion_ge_one _).trans (C.le_Ks n (H.p o)))
  exact (H.estimate vol frame hd o n).2.1.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hk _))

/-- Stable spectral rigidity for the true finite-time distortion
function of the original cocycle. -/
theorem equal_moduli [Nonempty M] (h : C.Equation11) (stable : ∀ i, ‖σ i‖ < 1) :
    ∀ i j, ‖σ i‖ = ‖σ j‖ := by
  intro i j
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun k => ‖σ k‖)
    ⟨i,Finset.mem_univ _⟩
  obtain ⟨cmp⟩ := H.comparison P conj hP hQ seg J hd k (stable k)
    (fun l => hk l (Finset.mem_univ _))
  have hmod := (model_modulus_of_eq11 C h cmp _ J.positive (fun _ => rfl)).2.2
  exact (hmod i).trans (hmod j).symm

end LiftedLeaf
end OneSided.SpectrumBridge
