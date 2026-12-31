module

public import OneSided.StrictTravel
public import OneSided.IntrinsicBack
public import OneSided.LeafCore

/-!
# A local model for all intrinsic stable leaves

Use the original one-step boxes to solve the forward equations with
horizontal initial data. The same graph parametrizes all nearby points
in any intrinsic atlas built for a positive power. This identification
does not require a continuous choice of chart inverses or an injectivity
assumption on the full box.
-/

@[expose] public section

open Function Metric Filter Set Topology
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M} (B : BlockCharts g S U)

/-- Simultaneous moving-chart coordinates. The trajectory is defined for
all horizontal inputs by an arbitrary extension beyond radius `R`. -/
structure StableModel (B : BlockCharts g S U) where
  R : ℝ
  pos : 0 < R
  ρ : ℝ
  radius : 0 < ρ
  q : ℝ
  nonneg : 0 ≤ q
  lt : q < 1
  traj : M → S → ℕ → S × U
  center : ∀ x n, traj x 0 n = 0
  horizontal : ∀ x s, ‖s‖ ≤ R → (traj x s 0).1 = s
  follows : ∀ x s n, g (B.φ (g^[n] x) (traj x s n)) =
    B.φ (g^[n+1] x) (traj x s (n+1))
  compare : ∀ x s t, ‖s‖ ≤ R → ‖t‖ ≤ R → ∀ n, dist (traj x s n) (traj x t n) ≤
    q ^ n * dist s t
  coord : M → M → S × U
  lift : ∀ x y, dist x y < ρ → B.φ x (coord x y) = y ∧ ‖coord x y‖ ≤ B.B * dist x y
  identify : ∀ x y, (∀ n : ℕ, dist (g^[n] x) (g^[n] y) < ρ) →
    ∀ n, traj x (coord x y).1 n = coord (g^[n] x) (g^[n] y)

/-- Solve the cross equations, not an a priori graph regularity assumption. -/
theorem stable_model [CompactSpace M] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U] :
    Nonempty B.StableModel := by
  classical
  obtain ⟨R,hR,C,ho,hφ,_,hB,_⟩ := B.boxes_spec
  choose P hP hf hu hp _ using C.forward_graph
  let ι (v : ClosedBox S U R) : S × U := (v.1.val,v.2.val)
  let σ (s : S) : closedBall (0 : S) R :=
    if h : ‖s‖ ≤ R then ⟨s, by rwa [mem_closedBall,dist_zero_right]⟩ else C.o.1
  have hσ (s : S) (hs : ‖s‖ ≤ R) : (σ s).val = s := by simp [σ,hs]
  have hσ' (s : closedBall (0 : S) R) : σ s.val = s := by
    apply Subtype.ext
    exact hσ _ (by simpa only [mem_closedBall,dist_zero_right] using s.property)
  have ho' : ι C.o = 0 := by rw [ho]; rfl
  choose l hl using fun x y => show ∃ z, dist x y < C.ρ →
      C.φ x z = y ∧ dist C.o z ≤ C.B * dist x y from by
    by_cases h : dist x y < C.ρ
    · obtain ⟨z,hz⟩ := C.lift x y h
      exact ⟨z,fun _ => hz⟩
    exact ⟨C.o,fun h' => (h h').elim⟩
  refine ⟨R,hR,C.ρ,C.pos,C.q,C.q.coe_nonneg,NNReal.coe_lt_one.mpr C.lt,
    fun x s n => ι (P x (σ s) n),?_,?_,?_,?_,fun x y => ι (l x y),?_,?_⟩
  · intro x n
    have hz : σ 0 = C.o.1 := Subtype.ext ((hσ _ (by rw [norm_zero]; exact hR.le)).trans
      (congrArg Prod.fst ho').symm)
    rw [hz,hu x _ (C.follows_center x)]
    exact ho'
  · intro x s hs
    exact (congrArg Subtype.val (hP x (σ s))).trans (hσ _ hs)
  · intro x s n
    simpa only [hφ,ι] using hf x (σ s) n
  · intro x s t hs ht n
    have h := hp x (σ s) (σ t) n
    rw [Subtype.dist_eq (σ s) (σ t),hσ _ hs,hσ _ ht] at h
    exact h
  · intro x y hxy
    obtain ⟨he,hb⟩ := hl x y hxy
    rw [hφ] at he
    rw [hB] at hb
    refine ⟨he,?_⟩
    change dist (ι C.o) (ι (l x y)) ≤ _ at hb
    rwa [ho',dist_zero_left] at hb
  · intro x y hxy n
    let u (i : ℕ) := l (g^[i] x) (g^[i] y)
    have follow : C.Follows x u := by
      intro i
      rw [show C.φ (g^[i] x) (u i) = _ from (hl _ _ (hxy i)).1,
        show C.φ (g^[i+1] x) (u (i+1)) = _ from (hl _ _ (hxy (i+1))).1,
        iterate_succ_apply' g i y]
    change ι (P x (σ (u 0).1.val) n) = ι (u n)
    rw [hσ',hu x u follow]

namespace StableModel

variable {B} (P : B.StableModel)

@[simp] theorem coord_center (x : M) : P.coord x x = 0 := by
  have h := (P.lift x x (by rw [dist_self]; exact P.radius)).2
  rw [dist_self,mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem coord_tendsto (x : M) : Tendsto (P.coord x) (𝓝 x) (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun y => B.B * dist x y) (𝓝 x) (𝓝 0) := by
    simpa using! (continuous_const.mul (continuous_const.dist continuous_id) :
      Continuous (fun y => B.B * dist x y)).tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [ball_mem_nhds x P.radius] with y hy
  rw [dist_zero_right]
  exact (P.lift x y ((dist_comm _ _).trans_lt (mem_ball.mp hy))).2

/-- Nearness for the intrinsic power metric keeps every intermediate
one-step iterate inside the chosen boxes. -/
theorem near [CompactSpace M] {N : ℕ} (hN : 0 < N) {A : PathAtlas (power g N)}
    {x : M} (z : OrbitLeaf A x) :
    ∀ᶠ w in 𝓝 z, ∀ n : ℕ, dist (g^[n] z.pt) (g^[n] w.pt) < P.ρ := by
  let block (y : M) (i : Fin N) := g^[i.val] y
  have hc : Continuous block := continuous_pi fun i => g.continuous.iterate i.val
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) P.ρ P.radius
  filter_upwards [ball_mem_nhds z hδ] with w hw
  have small (k : ℕ) : dist ((power g N)^[k] z.pt) ((power g N)^[k] w.pt) < δ :=
    ((z.reach_dist w).estimate k).trans_lt ((mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ A.nonneg A.lt.le)).trans_lt ((dist_comm _ _).trans_lt (mem_ball.mp hw)))
  intro n
  have h := (dist_pi_lt_iff P.radius).mp (hc' (small (n / N)))
    ⟨n % N,Nat.mod_lt n hN⟩
  rw [← Nat.mod_add_div n N,iterate_add_apply,iterate_add_apply,iterate_mul]
  exact h

end StableModel
end OneSided.BlockCharts
