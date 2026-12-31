module

public import OneSided.StableModel
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Strict tangency of the moving stable graph

A fixed long forward iterate makes all lifted secants small compared
to the horizontal distance of their initial points. Its derivative cannot
decrease the vertical component. Strict differentiability at the center
therefore bounds the initial vertical secant by an arbitrarily small
multiple of the horizontal distance. This argument uses no derivative
of the graph as an input.
-/

@[expose] public section

open Function Filter Topology Metric Set
open scoped NNReal
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M} (B : BlockCharts g S U)

/-- The vertical component cannot shrink under the exact linearized
travel map. This holds for arbitrary tangent vectors, including mixed ones. -/
theorem vertical_derivative (x : M) (n : ℕ) :
    ∃ L : S × U →L[ℝ] S × U, HasStrictFDerivAt (B.travelMap x n) L 0 ∧
      ∀ v, ‖v.2‖ ≤ ‖(L v).2‖ := by
  induction n with
  | zero => exact ⟨_,hasStrictFDerivAt_id _,fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨L,hd,hl⟩ := ih
    have he := B.strict_at_center (g^[n] x)
    rw [← B.travel_zero x n] at he
    refine ⟨_,he.comp _ hd,fun v => (hl v).trans ?_⟩
    let T := B.Q (g^[n] x) (g (g^[n] x))
    change ‖(L v).2‖ ≤ ‖T (L v).2‖
    have ht : ‖T.symm.toContinuousLinearMap‖ ≤ B.a :=
      (B.germ (g^[n] x)).self_of_nhds.2.1
    have ha : (B.a : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
    have h := T.symm.toContinuousLinearMap.le_opNorm (T (L v).2)
    rw [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (ht.trans ha))

namespace StableModel

variable {B} (P : B.StableModel)

/-- The local graph in the initial product coordinates. -/
def graph (x : M) (s : S) := P.traj x s 0

@[simp] theorem graph_zero (x : M) : P.graph x 0 = 0 := P.center x 0

theorem graph_bound (x : M) {s t : S} (hs : ‖s‖ ≤ P.R) (ht : ‖t‖ ≤ P.R) :
    dist (P.graph x s) (P.graph x t) ≤ dist s t := by
  simpa only [graph,pow_zero,one_mul] using P.compare x s t hs ht 0

theorem traj_tendsto (x : M) (n : ℕ) :
    Tendsto (fun s => P.traj x s n) (𝓝 0) (𝓝 0) := by
  have hl : LipschitzOnWith ⟨P.q^n,pow_nonneg P.nonneg n⟩
      (fun s => P.traj x s n) (closedBall (0 : S) P.R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [mem_closedBall,dist_zero_right] at hs ht
    exact P.compare x s t hs ht n
  have hc := hl.continuousOn.continuousAt (closedBall_mem_nhds _ P.pos)
  simpa only [P.center] using hc.tendsto

theorem travel_graph (x : M) (n : ℕ) :
    ∀ᶠ s in 𝓝 (0 : S), B.travelMap x n (P.graph x s) = P.traj x s n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    let u := g^[n] x
    have ht : Tendsto (fun s => (u,g u,P.traj x s n,P.traj x s (n+1)))
        (𝓝 0) (𝓝 (u,g u,0,0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        ((P.traj_tendsto x n).prodMk_nhds (P.traj_tendsto x (n+1))))
    filter_upwards [ih,ht.eventually (B.germ u)] with s hs he
    rw [travelMap,comp_apply,hs]
    apply he.2.2.2.mp
    simpa only [iterate_succ_apply',u] using P.follows x s n

/-- Fix the iterate first, then shrink the neighborhood to control its
nonlinear error for pairs of arbitrary graph points. -/
theorem vertical_small (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : S × S in 𝓝 (0,0),
      dist (P.graph x p.1).2 (P.graph x p.2).2 ≤ ε * dist p.1 p.2 := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.nonneg P.lt).eventually_lt_const
    (half_pos hε)).exists
  obtain ⟨L,hL,hvert⟩ := B.vertical_derivative x n
  have hg : Tendsto (P.graph x) (𝓝 0) (𝓝 0) := P.traj_tendsto x 0
  have he := (hg.prodMap_nhds hg).eventually (hL.isLittleO.def (half_pos hε))
  have hnear : ∀ᶠ s in 𝓝 (0 : S), ‖s‖ ≤ P.R ∧
      B.travelMap x n (P.graph x s) = P.traj x s n := by
    filter_upwards [closedBall_mem_nhds (0 : S) P.pos,P.travel_graph x n] with s hs ht
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hs,ht⟩
  filter_upwards [prod_mem_nhds hnear hnear,he] with w hw h
  rcases w with ⟨s,t⟩
  have hs : ‖s‖ ≤ P.R := hw.1.1
  have ht : ‖t‖ ≤ P.R := hw.2.1
  let v := P.graph x s - P.graph x t
  let d := B.travelMap x n (P.graph x s) - B.travelMap x n (P.graph x t)
  have h₁ : ‖d‖ ≤ ε/2 * dist s t := by
    unfold d
    rw [← dist_eq_norm, show B.travelMap x n (P.graph x s) = P.traj x s n from hw.1.2,
      show B.travelMap x n (P.graph x t) = P.traj x t n from hw.2.2]
    exact (P.compare x s t hs ht n).trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)
  have h₂ : ‖d - L v‖ ≤ ε/2 * dist s t := by
    apply (show ‖d - L v‖ ≤ ε/2 * ‖v‖ from h).trans
    exact mul_le_mul_of_nonneg_left
      (by unfold v; rw [← dist_eq_norm]; exact P.graph_bound x hs ht) (half_pos hε).le
  rw [dist_eq_norm]
  exact ((hvert v).trans (norm_snd_le _)).trans
    ((norm_le_insert d (L v)).trans ((add_le_add h₁ h₂).trans_eq (by rw [← add_mul,add_halves])))

/-- The derivative at zero is exactly the horizontal inclusion. -/
theorem strict_graph (x : M) :
    HasStrictFDerivAt (P.graph x) (ContinuousLinearMap.inl ℝ S U) 0 := by
  apply HasStrictFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have he : ∀ᶠ s in 𝓝 (0 : S), (P.graph x s).1 = s := by
    filter_upwards [closedBall_mem_nhds (0 : S) P.pos] with s hs
    exact P.horizontal _ _ (by simpa only [mem_closedBall,dist_zero_right] using hs)
  filter_upwards [P.vertical_small x hε,prod_mem_nhds he he] with w hw he'
  rcases w with ⟨s,t⟩
  change ‖P.graph x s - P.graph x t - (s-t,(0 : U))‖ ≤ ε * ‖s-t‖
  rw [Prod.norm_def,Prod.fst_sub,Prod.fst_sub,Prod.snd_sub,Prod.snd_sub,
    show (P.graph x s).1 = s from he'.1,show (P.graph x t).1 = t from he'.2,
    sub_self,norm_zero,sub_zero,max_eq_right (norm_nonneg _)]
  simpa only [dist_eq_norm] using hw

/-- Restrict the derivative of a finite composition to the stable graph. -/
theorem strict_restriction (x : M) (n : ℕ) :
    HasStrictFDerivAt (fun s => (B.travelMap x n (P.graph x s)).1)
      (segment g B.stable n x).toContinuousLinearMap 0 := by
  obtain ⟨L,hL,he⟩ := B.strict_travel_derivative x n
  rw [← P.graph_zero x] at hL
  have hd := (hL.comp _ (P.strict_graph x)).fst
  have hmap : (ContinuousLinearMap.fst ℝ S U).comp (L.comp (ContinuousLinearMap.inl ℝ S U)) =
      (segment g B.stable n x).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => congrArg Prod.fst (he v)
  rwa [hmap] at hd

end StableModel
end OneSided.BlockCharts
