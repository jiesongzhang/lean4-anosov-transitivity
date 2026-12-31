module

public import OneSided.LocalProjections

/-!
# Stable projections from locally Hölder frames

Write a full adapted frame in fixed tangent coordinates. Only the
forward matrix is required to be Hölder. Inversion is locally Lipschitz
at each invertible matrix, so the first row of the inverse has the same
local exponent. No global choice of a continuous frame is needed.
-/

@[expose] public section
open Manifold Function Filter Bundle Topology Set

namespace OneSided.AnosovSplitting

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [MetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [IsManifold I 1 M] (A : AnosovSplitting I f S U)

/-- In tangent coordinates at x, the first columns of Q y agree with an orthonormal
stable frame modulo U. The complementary unstable frame needs no
normalization. The two subspaces need not be orthogonal. -/
def HolderFrames (S U : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ x : M, ∃ (e : ∀ y, S y ≃ₗᵢ[ℝ] E) (Q : M → ((E × V) ≃L[ℝ] W)) (K α : ℝ),
    0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧
    (∀ᶠ y in 𝓝 x, ∀ z : E × V,
       (trivializationAt W (TangentSpace I) x).symmL ℝ y (Q y z) -
         ((e y).symm z.1).val ∈ U y) ∧
    ∀ᶠ t : M × M in 𝓝 (x,x),
      ‖(Q t.2 : (E × V) →L[ℝ] W) - (Q t.1 : (E × V) →L[ℝ] W)‖ ≤ K * dist t.1 t.2 ^ α

set_option backward.isDefEq.respectTransparency false in
private theorem inverse_row [CompleteSpace (E × V)] {x : M}
    (Q : M → ((E × V) ≃L[ℝ] W)) {K α : ℝ} (hK : 0 ≤ K) (ha : 0 < α)
    (hh : ∀ᶠ t : M × M in 𝓝 (x,x),
      ‖(Q t.2 : (E × V) →L[ℝ] W) - (Q t.1 : (E × V) →L[ℝ] W)‖ ≤ K * dist t.1 t.2 ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : M × M in 𝓝 (x,x),
      ‖(ContinuousLinearMap.fst ℝ E V).comp (Q t.2).symm.toContinuousLinearMap -
        (ContinuousLinearMap.fst ℝ E V).comp (Q t.1).symm.toContinuousLinearMap‖ ≤
          C * dist t.1 t.2 ^ α := by
  let D (y : M) := (Q y : (E × V) →L[ℝ] W)
  have hD : Tendsto D (𝓝 x) (𝓝 (D x)) := by
    have ht : Tendsto (fun y => (x,y)) (𝓝 x) (𝓝 (x,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hlim : Tendsto (fun y => K * dist x y ^ α) (𝓝 x) (𝓝 (K * dist x x ^ α)) :=
      (continuousAt_const.mul ((continuousAt_const.dist continuousAt_id).rpow_const
        (Or.inr ha.le))).tendsto
    rw [dist_self,Real.zero_rpow ha.ne',mul_zero] at hlim
    refine (tendsto_iff_dist_tendsto_zero (f := D) (a := D x)).mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [ht.eventually hh] with y hy
    exact (dist_eq_norm (D y) (D x)).trans_le hy
  obtain ⟨L,s,hs,hl⟩ := (contDiffAt_map_inverse (n := 1) (Q x)).exists_lipschitzOnWith
  have ht := hD.prodMap_nhds hD
  refine ⟨L * K,by positivity,?_⟩
  filter_upwards [ht.eventually (prod_mem_nhds hs hs),hh] with ⟨y,z⟩ hyz he
  have hb := hl.dist_le_mul (D z) hyz.2 (D y) hyz.1
  simp only [D,dist_eq_norm,ContinuousLinearMap.inverse_equiv] at hb
  rw [← ContinuousLinearMap.comp_sub,mul_assoc]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E V))).trans
      (hb.trans (mul_le_mul_of_nonneg_left he (by positivity)))

theorem holderProjection_of_frames [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (h : HolderFrames S U E V) : A.HolderProjection E := by
  intro x
  obtain ⟨e,Q,K,α,hK,ha,ha',hq,hh⟩ := h x
  let _ := FiniteDimensional.completeSpace ℝ (E × V)
  obtain ⟨C,hC,hr⟩ := inverse_row Q hK ha hh
  refine ⟨e,fun y => (ContinuousLinearMap.fst ℝ E V).comp (Q y).symm.toContinuousLinearMap,
    C,α,hC,ha,ha',?_,hr⟩
  let B := trivializationAt W (TangentSpace I) x
  have hx : x ∈ B.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  filter_upwards [hq,B.open_baseSet.mem_nhds hx] with y hy hby
  intro v
  let z := (Q y).symm (B.continuousLinearMapAt ℝ y v)
  have hu : v - ((e y).symm z.1).val ∈ U y := by
    have hv := hy z
    rw [show Q y z = B.continuousLinearMapAt ℝ y v from (Q y).apply_symm_apply _,
      B.symmL_continuousLinearMapAt hby] at hv
    exact hv
  have he : A.proj y v = (e y).symm z.1 := by
    have hz : A.proj y (v - ((e y).symm z.1).val) = 0 :=
      Submodule.projectionOnto_apply_right (A.split y) ⟨_,hu⟩
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).trans
      (Submodule.projectionOnto_apply_left (A.split y) ((e y).symm z.1))
  rw [he]
  exact (e y).apply_symm_apply _

end OneSided.AnosovSplitting
