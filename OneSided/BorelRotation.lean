module

public import OneSided.GraphTransition
public import OneSided.BlockRemainder

/-!
# A Borel choice of horizontal coordinates up to pointwise isometry

Choose centers from a countable dense set with geometrically decreasing
error. Transport each approximate coordinate successively to the
earlier centers. This is measurable at every finite stage, even when
the original frames have no measurable dependence on their labels.
Hölder comparison makes the transported values Cauchy. A cluster
point of the isometries identifies their limit with the original
coordinate in a single new frame for each center.
-/

@[expose] public section
open Function Filter Metric Set Topology TopologicalSpace MeasureTheory
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E}

private theorem rotation_limit [FiniteDimensional ℝ E] (R : ℕ → E ≃ₗᵢ[ℝ] E) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ v : E, Tendsto (fun n => R (φ n) v) atTop (𝓝 (O.symm v)) := by
  let T (n) : E →L[ℝ] E := R n
  have hb (n) : T n ∈ closedBall (0 : E →L[ℝ] E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖R n x‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,one_mul]
  obtain ⟨L,_,φ,hφ,hL⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hc (v : E) : Tendsto (fun n => R (φ n) v) atTop (𝓝 (L v)) :=
    (((show Continuous (fun T : E →L[ℝ] E => T v) by fun_prop).tendsto L).comp hL)
  let I : E →ₗᵢ[ℝ] E := {
    toLinearMap := L.toLinearMap
    norm_map' := fun v => tendsto_nhds_unique (hc v).norm
      (by simpa only [LinearIsometryEquiv.norm_map] using
        (tendsto_const_nhds (x := ‖v‖) (f := atTop (α := ℕ)))) }
  exact ⟨(I.toLinearIsometryEquiv rfl).symm,φ,hφ,hc⟩

namespace HolderChords

private def back (J : M → M → E ≃ₗᵢ[ℝ] E) (x y : M) : E ≃ₗᵢ[ℝ] E :=
  (J x y).trans (J x x).symm

private def chain (J : M → M → E ≃ₗᵢ[ℝ] E) (x : ℕ → M) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | n + 1 => (back J (x n) (x (n+1))).trans (chain J x n)

omit [MetricSpace M] [CompactSpace M] in
private theorem chain_eq {x y : ℕ → M} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    chain J x n = chain J y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,h n (by omega),h (n+1) le_rfl,ih (fun i hi => h i (by omega))]

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] (G : B.HolderChords J)

omit [BorelSpace E] in
private theorem approximations {r : ℝ} (hr : 0 < r) (P : B.StableModel)
    (J : M → M → E ≃ₗᵢ[ℝ] E) :
    ∃ a : M → ℕ → M, (∀ x n, dist x (a x n) < r*(1/2)^n) ∧
      ∀ n, Measurable (fun p : M × M =>
        chain J (a p.1) n (P.coord (a p.1 n) (a p.2 n)).1) := by
  classical
  have ex (n : ℕ) (x : M) : ∃ j : ℕ, dist x (denseSeq M j) < r*(1/2)^n :=
    (denseRange_denseSeq M).exists_dist_lt x (by positivity)
  let k (n : ℕ) (x : M) := Nat.find (ex n x)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (ex n)
    (fun j => measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  let a (x) (n) := denseSeq M (k n x)
  refine ⟨a,fun x n => Nat.find_spec (ex n x),fun n => ?_⟩
  let label (x) (j : Fin (n+1)) := k j.val x
  let b (c : Fin (n+1) → ℕ) (i : ℕ) :=
    denseSeq M (if h : i < n+1 then c ⟨i,h⟩ else 0)
  have he (x) (i : ℕ) (hi : i ≤ n) : b (label x) i = a x i := by
    unfold b
    rw [dite_eq_left (Nat.lt_succ_of_le hi)]
  let u (p : (Fin (n+1) → ℕ) × ℕ) :=
    chain J (b p.1) n (P.coord (b p.1 n) (denseSeq M p.2)).1
  have hl : Measurable label := Measurable.of_eval (fun j => hk j.val)
  have hm := (measurable_of_countable u).comp
    ((hl.comp measurable_fst).prodMk ((hk n).comp measurable_snd))
  have heq (p : M × M) : u (label p.1,k n p.2) =
      chain J (a p.1) n (P.coord (a p.1 n) (a p.2 n)).1 := by
    dsimp only [u]
    rw [chain_eq n (he p.1),he _ _ le_rfl]
  exact (funext heq) ▸ hm

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] in
private theorem compare_back (P : B.StableModel)
    {x y z w : M} (hx : ‖P.coord x z‖ ≤ G.r) (hy : ‖P.coord y w‖ ≤ G.r)
    (hx' : B.φ x (P.coord x z) = z) (hy' : B.φ y (P.coord y w) = w)
    {s : ℝ} (hs : s < G.r) (h : dist x y + dist z w ≤ s) :
    dist (P.coord x z).1 (back J x y (P.coord y w).1) ≤ G.K * s ^ G.α := by
  have hc := G.compare x y (P.coord x z) (P.coord y w) hx hy
    ((le_add_of_nonneg_right dist_nonneg).trans_lt (h.trans_lt hs))
  rw [hx',hy'] at hc
  rw [← (back J x y).symm.isometry.dist_eq,LinearIsometryEquiv.symm_apply_apply,dist_comm]
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg) h G.positive.le) G.nonneg)

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] in
private theorem approximation_limit (P : B.StableModel)
    {r : ℝ} (hr : 0 < r) (hr' : 4*r < G.r)
    (hl : ∀ x z, dist x z < 4*r →
      B.φ x (P.coord x z) = z ∧ ‖P.coord x z‖ ≤ G.r)
    (a : M → ℕ → M) (ha : ∀ x n, dist x (a x n) < r*(1/2)^n)
    {x z : M} (hz : dist x z < r) (O : E ≃ₗᵢ[ℝ] E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hO : ∀ v : E, Tendsto (fun n => chain J (a x) (φ n)
      (back J (a x (φ n)) x v)) atTop (𝓝 (O.symm v))) :
    Tendsto (fun n => chain J (a x) n (P.coord (a x n) (a z n)).1)
      atTop (𝓝 (O.symm (P.coord x z).1)) := by
  let t (n : ℕ) := 4*r*(1/2)^n
  have ht (n) : t n < G.r := (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).trans_lt hr'
  have hc (y : M) (n : ℕ) : dist (a y n) y < r := by
    rw [dist_comm]
    exact (ha y n).trans_le (mul_le_of_le_one_right hr.le
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hb (n) := hl (a x n) (a z n) (by
    linarith only [dist_triangle (a x n) x (a z n),dist_triangle_right x (a z n) z,
      hc x n,hc z n,hz,hr])
  let v (n) := chain J (a x) n (P.coord (a x n) (a z n)).1
  have bound (y : M) (n m : ℕ) (hm : n ≤ m) :
      dist (a y n) (a y m) ≤ 2*r*(1/2)^n := by
    have h₁ := ha y n
    have h₂ := (ha y m).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) hr.le)
    linarith only [dist_triangle_left (a y n) (a y m) y,h₁,h₂]
  have hC : CauchySeq v := by
    apply cauchySeq_of_le_geometric ((1/2 : ℝ)^G.α) (G.K * (4*r)^G.α)
      (Real.rpow_lt_one (by norm_num) (by norm_num) G.positive)
    intro n
    have h₁ := G.compare_back P (hb n).2 (hb (n+1)).2 (hb n).1 (hb (n+1)).1 (ht n)
      (by unfold t; linarith only [bound x n (n+1) (by omega),bound z n (n+1) (by omega)])
    unfold v
    rw [chain,LinearIsometryEquiv.trans_apply,(chain J (a x) n).isometry.dist_eq]
    unfold t at h₁
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_pow_comm (by norm_num),
      ← mul_assoc] at h₁
    exact h₁
  apply tendsto_nhds_of_cauchySeq_of_subseq hC hφ.tendsto_atTop
  have hlim : Tendsto (fun n => G.K * (t n)^G.α) atTop (𝓝 0) := by
    have hu : Tendsto t atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num)).const_mul (4*r)
    simpa only [mul_zero] using (hu.rpow_const_nhds_zero G.positive).const_mul G.K
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim' := (hlim.comp hφ.tendsto_atTop).add
    (tendsto_iff_dist_tendsto_zero.mp (hO (P.coord x z).1))
  rw [add_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hlim' (Eventually.of_forall fun _ => dist_nonneg) ?_
  obtain ⟨he,hb'⟩ := hl x z (by linarith)
  refine Eventually.of_forall fun n => ?_
  apply (dist_triangle _ _ _).trans (add_le_add _ le_rfl)
  simp only [v,comp_apply,(chain J (a x) (φ n)).isometry.dist_eq]
  have hv := G.compare_back P (hb (φ n)).2 hb' (hb (φ n)).1 he (ht (φ n)) (by
    rw [dist_comm _ x,dist_comm _ z]
    unfold t
    linarith only [ha x (φ n),ha z (φ n),dist_nonneg (x := x) (y := a x (φ n))])
  exact hv

variable [FiniteDimensional ℝ E]

include G in
/-- The isometries orient the original horizontal coordinates. They
need no measurability in the initial frame labels. -/
theorem exists_borel_rotation (P : B.StableModel) :
    ∃ (O : M → E ≃ₗᵢ[ℝ] E) (r : ℝ), 0 < r ∧
      ∃ F : M × M → E, Measurable F ∧
        ∀ x z, dist x z < r → F (x,z) = (O x).symm (P.coord x z).1 := by
  classical
  obtain ⟨d,hd,hl⟩ := P.coord_small G.radius
  let r := min d G.r / 8
  have hr : 0 < r := div_pos (lt_min hd G.radius) (by norm_num)
  have hr' : 4*r < min d G.r := by unfold r; linarith [lt_min hd G.radius]
  have h (x z) (hz : dist x z < 4*r) :
      B.φ x (P.coord x z) = z ∧ ‖P.coord x z‖ ≤ G.r := by
    obtain ⟨he,_,hu⟩ := hl x z (hz.trans (hr'.trans_le (min_le_left _ _)))
    exact ⟨he,by simpa only [mem_closedBall,dist_zero_right] using hu⟩
  obtain ⟨a,ha,hm⟩ := approximations hr P J
  choose O φ hφ hO using fun x => rotation_limit
    (fun n => (back J (a x n) x).trans (chain J (a x) n))
  let s := {p : M × M | dist p.1 p.2 < r}
  let F (p : s) := (O p.val.1).symm (P.coord p.val.1 p.val.2).1
  have hF : Measurable F := by
    apply measurable_of_tendsto_metrizable (fun n => (hm n).comp measurable_subtype_coe)
    rw [tendsto_pi_nhds]
    intro p
    exact G.approximation_limit P hr (hr'.trans_le (min_le_right _ _)) h a ha
      (x := p.val.1) (z := p.val.2) p.property (O p.val.1) _ (hφ _) (hO _)
  have hs : MeasurableSet s := measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const
  refine ⟨O,r,hr,extend (Subtype.val : s → M × M) F (fun _ => 0),
    (MeasurableEmbedding.subtype_coe hs).measurable_extend hF measurable_const,?_⟩
  intro x z hz
  exact Subtype.val_injective.extend_apply F (fun _ => 0) (⟨(x,z),hz⟩ : s)

end HolderChords
end OneSided.BlockCharts
