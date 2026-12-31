module

public import OneSided.UnstableRegularCalculus
public import OneSided.UnstableRegularTransport
public import OneSided.UnstableRegularOperator
public import OneSided.UnstableRegularPower

/-!
# From pointwise derivative estimates to the two-point contraction
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {a b y : M} {L : ℝ} {n : ℕ}

omit [I.Boundaryless] in
lemma Q_at (h : ∀ x, IsCompl (S x) (U x)) (hy : y ∈ domain I a) :
    Q h a (extChartAt I a y) = coord (h y).symm (read I a y) (write I a y) := by
  rw [Q,(extChartAt I a).left_inv (domain_iff.mp hy)]
  rfl

variable (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

set_option backward.isDefEq.respectTransparency false in
lemma coordinate_estimates
    (H : Bunched (hf.of_le one_le_two) (hi.of_le one_le_two) A L n)
    (ha : y ∈ domain I a) (hb : (power f n).symm y ∈ domain I b) :
    let g := power f n
    let t := extChartAt I a y
    let F := Fwd I g a b t
    let B := Back I g a b t
    let T := Q A.split b (chartMap I g.symm a b t)
    let P := Q A.split a t
    (F*B = 1 ∧ (1-P)*F*(1-T) = (1-P)*F ∧ T*B*P = B*P) ∧
    (‖read I b (g.symm y)‖ ≤ L → ‖write I b (g.symm y)‖ ≤ L →
      ‖read I a y‖ ≤ L → ‖write I a y‖ ≤ L →
      ‖(1-P)*F‖ * ‖B*P‖ * (‖B‖+1) < 1/2) := by
  let g := power f n
  have hg : ContMDiff I I 2 g := hf.iterate n
  have hj : ContMDiff I I 2 g.symm := hi.iterate n
  have he := (chart_step_calc hg hj ha hb).2.2
  obtain ⟨x,rfl⟩ := g.surjective y
  change g.symm (g x) ∈ domain I b at hb
  rw [g.symm_apply_apply] at hb
  obtain ⟨C,d,R,hc,h⟩ := H
  let D := stableSpace.ambient (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num)) n x
  let X := (read I a (g x)).comp (D.toContinuousLinearMap.comp (write I b x))
  let Y := (read I b x).comp (D.symm.toContinuousLinearMap.comp (write I a (g x)))
  have hx : Fwd I g a b (extChartAt I a (g x)) = X := fwd_at hg hb ha
  have hy : Back I g a b (extChartAt I a (g x)) = Y := by
    have hyx : Y*X = 1 := inv_coord D _ _ _ _ (read_write hb) (write_read ha)
    rw [hx] at he
    calc
      _ = Y * (X * Back I g a b (extChartAt I a (g x))) := by rw [← mul_assoc,hyx,one_mul]
      _ = Y := by rw [he,mul_one]
  dsimp only
  rw [hx,hy,chartMap_at _ ha,g.symm_apply_apply,Q_at A.split ha,Q_at A.split hb]
  refine ⟨(h x).identities _ _ _ _ (write_read hb) (write_read ha) (read_write hb)
    (read_write ha),fun h₁ h₂ h₃ h₄ => ?_⟩
  exact lt_of_le_of_lt ((h x).coordinates _ _ _ _ (write_read ha) h₁ h₂ h₃ h₄) hc

lemma coordinate_step (H : Bunched (hf.of_le one_le_two) (hi.of_le one_le_two) A L n)
    (ha : y ∈ domain I a) (hb : (power f n).symm y ∈ domain I b)
    (hq : ContinuousAt (Q A.split a) (extChartAt I a y))
    (h₁ : ‖read I b ((power f n).symm y)‖ ≤ L) (h₂ : ‖write I b ((power f n).symm y)‖ ≤ L)
    (h₃ : ‖read I a y‖ ≤ L) (h₄ : ‖write I a y‖ ≤ L) :
    ∃ R : Step (off (Q A.split a)) (off (Q A.split b)) (extChartAt I a y),
      R.g (extChartAt I a y) = extChartAt I b ((power f n).symm y) := by
  let g := power f n
  have hg : ContMDiff I I 2 g := hf.iterate n
  have hj : ContMDiff I I 2 g.symm := hi.iterate n
  obtain ⟨hF,hB,_⟩ := chart_step_calc hg hj ha hb
  have hs := (coordinate_estimates A hf hi H ha hb).2 h₁ h₂ h₃ h₄
  obtain ⟨R,hR⟩ := operator_step (T := Q A.split b) (B := Back I g a b)
    hq hF (hB.hasStrictFDerivAt_fderiv (by norm_num))
    (hB.fderiv_right (m := 1) (by norm_num)).continuousAt hs (by
      filter_upwards [near_chart ha hb] with t ht
      obtain ⟨z,hz,hw,rfl⟩ := ht
      exact (coordinate_estimates A hf hi H hz hw).1)
  exact ⟨R,by rw [hR,chartMap_at _ ha]⟩

end OneSided.UnstableRegular
