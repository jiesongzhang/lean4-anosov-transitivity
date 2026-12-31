module

public import OneSided.UnstableRegularCoordinateEstimate

/-!
# A single power gives contraction in every chart of bounded size
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

theorem rates {q : ℝ} (hq : 0 < q) (hq' : q < 1) (H J : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      (Real.exp (ε*n) * J^2 + J*(H*q^n)*(J*(H*q^n)+1)) * (J*(H*q^n)) < 1/2 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t * q < 1 :=
    (Real.continuous_exp.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hq'))
  obtain ⟨ε,hε,hε'⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul H
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hε').const_mul (J^3 * H)
  have h₃ := h₁.const_mul J
  have ht := h₂.add ((h₃.mul (h₃.add_const 1)).mul h₃)
  simp only [mul_zero,zero_mul,zero_add] at ht
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
  rw [mul_comm ε,Real.exp_nat_mul]
  rw [mul_pow] at hn
  exact lt_of_eq_of_lt (by ring) hn

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)] [CompactSpace M] [Nonempty M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

def Bunched (A : AnosovSplitting I f S U) (L : ℝ) (n : ℕ) : Prop :=
  ∃ C d R : ℝ, (R*(L^2*C)^2 + L^2*C*d*(L^2*C*d+1)) * (L^2*C*d) < 1/2 ∧
    ∀ x, Estimates (A.split x) (A.split (f^[n] x))
      (stableSpace.ambient (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)
      C d R

include A hf hi

omit [Nonempty M] in
theorem bunched_power (rate : StableRate I f) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, Bunched hf hi A L n := by
  obtain ⟨m,b,hb⟩ := (A.powers (hf.mdifferentiable one_ne_zero)).exists
  obtain ⟨B,hB,hu⟩ := uniform_proj A.split hb (hf.iterate m)
  let C := 1+B
  have hC : 0 ≤ C := by unfold C; positivity
  have hS (x : M) (v : TangentSpace I x) : ‖proj (A.split x) v‖ ≤ C * ‖v‖ := by
    rw [proj_sub]
    simpa [C,add_mul] using (norm_sub_le v _).trans
      (add_le_add (le_refl ‖v‖) (hu x v))
  obtain ⟨H,q,hH,hq,hq',h⟩ := A.bounds
  obtain ⟨ε,hε,he⟩ := rates hq hq' H (L^2*C)
  filter_upwards [he,rate ε hε] with n hn hr
  refine ⟨C,H*q^n,Real.exp (ε*n),hn,fun x => ?_⟩
  refine ⟨hC,by positivity,by positivity,hS x,hS _,fun y =>
    (hu _ y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)),
    AnosovSplitting.maps_iterate (hf.mdifferentiable one_ne_zero) A.stable n x,
    AnosovSplitting.maps_iterate (hf.mdifferentiable one_ne_zero) A.unstable n x,
    (h n x).1,(h n x).2,?_⟩
  intro u hu v hv
  rw [A.stable_eq] at hu hv
  exact hr x u hu v hv

theorem equation11_bunched
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero))
    (L : ℝ) : ∀ᶠ n : ℕ in atTop, Bunched hf hi A L n :=
  bunched_power A hf hi ((stableSpace.equation11_iff_stretch hf hi).mp rate) L

end OneSided.UnstableRegular
