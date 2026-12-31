module

public import OneSided.BlockCoordinates
public import OneSided.PowerDisks

/-!
# Intrinsic coordinates for powers from a single-step graph

Restricting the horizontal radius puts every pair of graph points in a
common orbit core. The short-arc estimate then controls the intrinsic
distance. In the opposite direction use the pointwise inverse estimate
on the ambient chart.
-/

@[expose] public section

open Set Metric Function
open scoped NNReal
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (B : BlockCharts g S U)

include B in
/-- Parametrize a neighborhood in any intrinsic stable atlas for a power.
Neither the rates nor the chart constants need to agree. -/
theorem leaf_chart {H : ℝ} (hH : 1 ≤ H)
    (hinv : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q)
    {N : ℕ} (hN : 0 < N) (A : PathAtlas (power g N)) (x : M) :
    ∃ (f : S → OrbitLeaf A x) (r t : ℝ) (K : ℝ≥0),
      0 < r ∧ 0 < t ∧ f 0 = OrbitLeaf.center A x ∧
      ball (OrbitLeaf.center A x) t ⊆ f '' ball 0 r ∧
      LipschitzOnWith K f (ball 0 r) ∧
      ∀ s ∈ ball 0 r, ∃ L > (0 : ℝ), ∀ u ∈ ball 0 r, dist s u ≤ L * dist (f s) (f u) := by
  classical
  obtain ⟨R,hR,C,ho,hφ,-⟩ := B.boxes_spec
  obtain ⟨δ,hδ,hsec⟩ := B.inverse_secants hH hinv
  let r := min (min R δ) (min A.γ A.δ / (2*C.A))
  have hp := mul_pos zero_lt_two C.posA
  have hr : 0 < r := lt_min (lt_min hR hδ) (div_pos (lt_min A.radius_pos A.small_pos) hp)
  have hr' : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have ho' : C.o.1.val = 0 := by rw [ho]; rfl
  let i (s : S) : closedBall (0 : S) R :=
    if hs : s ∈ ball (0 : S) r then ⟨s,ball_subset_closedBall (ball_subset_ball hr' hs)⟩ else C.o.1
  have hval (s) (hs : s ∈ ball (0 : S) r) : (i s).val = s := by simp only [i,dite_eq_left hs]
  have hi (s) : dist (i s) C.o.1 < r := by
    by_cases hs : s ∈ ball (0 : S) r
    · rw [Subtype.dist_eq,hval s hs,ho']
      exact hs
    simpa only [i,dite_eq_right hs,dist_self] using hr
  have hi₀ : i 0 = C.o.1 := Subtype.ext ((hval 0 (mem_ball_self hr)).trans ho'.symm)
  obtain ⟨P,hP,hf,hu,hp',-⟩ := C.forward_graph x
  have hP₀ : P (i 0) = fun _ => C.o := by rw [hi₀]; exact hu _ (C.follows_center x)
  let ψ (s : S) := C.φ x (P (i s) 0)
  have hψ₀ : ψ 0 = x := by unfold ψ; rw [hP₀,C.center]
  have hb (s u : S) (n : ℕ) :
      dist (g^[n] (ψ s)) (g^[n] (ψ u)) ≤ C.A * dist (i s) (i u) := by
    unfold ψ
    rw [C.follows_image (hf _),C.follows_image (hf _)]
    exact (C.chart _ _ _).trans (mul_le_mul_of_nonneg_left ((hp' _ _ _).trans
      (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ C.q.coe_nonneg
        (NNReal.coe_lt_one.mpr C.lt).le))) C.posA.le)
  have hc (s u : S) : C.A * dist (i s) (i u) < min A.γ A.δ := by
    have hsu : dist (i s) (i u) < 2*r := by
      linarith [dist_triangle_right (i s) (i u) C.o.1,hi s,hi u]
    have hd := (le_div_iff₀ hp).mp (show r ≤ min A.γ A.δ / (2*C.A) from min_le_right _ _)
    linarith only [mul_lt_mul_of_pos_left hsu C.posA,hd]
  have hreach (s u : S) : Reach (power g N) A.θ (A.C * dist (ψ s) (ψ u)) (ψ s) (ψ u) := by
    refine A.short (fun n => ?_) ((hb s u 0).trans_lt (lt_min_iff.mp (hc s u)).2)
    have hn := (hb u s (N*n)).trans_lt (lt_min_iff.mp (hc u s)).1
    rw [iterate_mul] at hn
    exact hn.le
  let f (s : S) : OrbitLeaf A x := ⟨ψ s,by rw [← hψ₀]; exact A.asymptotic (hreach 0 s)⟩
  have hf₀ : f 0 = OrbitLeaf.center A x := OrbitLeaf.ext hψ₀
  obtain ⟨b,hb₀,hnear⟩ := C.power_near N hN A.toOrbitRates
  let t := min A.γ (min b (r/C.B))
  have ht : 0 < t := lt_min A.radius_pos (lt_min hb₀ (div_pos hr C.posB))
  refine ⟨f,r,t,⟨A.C*C.A,mul_nonneg A.C_pos.le C.posA.le⟩,hr,ht,hf₀,?_,?_,?_⟩
  · intro p hmem
    obtain ⟨hγ,hρ,hb'⟩ := (show dist p (OrbitLeaf.center A x) < A.γ ∧
      dist p (OrbitLeaf.center A x) < b ∧ dist p (OrbitLeaf.center A x) < r/C.B by
        simpa only [mem_ball,t,lt_min_iff] using hmem)
    have hcore : p.pt ∈ orbitCore (power g N) A.γ x := fun n =>
      ((p.reach_dist (OrbitLeaf.center A x)).estimate n).trans
        ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans hγ.le)
    have hx : dist x p.pt ≤ dist p (OrbitLeaf.center A x) :=
      (dist_comm _ _).trans_le (p.ambient_le (OrbitLeaf.center A x))
    choose z he hd using fun n => C.lift _ _ (hnear x _ hcore (hx.trans_lt hρ) n)
    have hz : C.Follows x z := by
      intro n
      rw [he,he,iterate_succ_apply' g n p.pt]
    have hs : (z 0).1.val ∈ ball (0 : S) r := by
      rw [mem_ball,dist_comm]
      apply (congrArg (fun a : S => dist a (z 0).1.val) ho'.symm).trans_lt
      exact (max_le_iff.mp (hd 0)).1.trans_lt
        ((mul_comm _ _).trans_lt ((lt_div_iff₀ C.posB).mp (hx.trans_lt hb')))
    have hiz : i (z 0).1.val = (z 0).1 := Subtype.ext (hval _ hs)
    refine ⟨_,hs,OrbitLeaf.ext ?_⟩
    change ψ (z 0).1.val = p.pt
    unfold ψ
    rw [hiz,hu z hz]
    exact he 0
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs u hu'
    have hd := hb s u 0
    rw [Subtype.dist_eq,hval s hs,hval u hu'] at hd
    apply ((f s).dist_le (f u) (hreach s u)).trans
    change A.C * dist (ψ s) (ψ u) ≤ A.C * C.A * dist s u
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd A.C_pos.le
  · let Z (s : S) := ((P (i s) 0).1.val,(P (i s) 0).2.val)
    have hz (s u) : dist (Z s) (Z u) = dist (i s) (i u) := by
      have h' := hp' (i s) (i u) 0
      rw [pow_zero,one_mul] at h'
      change dist (P (i s) 0) (P (i u) 0) = _
      apply le_antisymm h'
      rw [Prod.dist_eq,hP,hP]
      exact le_max_left _ _
    have hz₀ : Z 0 = 0 := by unfold Z; rw [hP₀,ho]; rfl
    have hsmall (s) : Z s ∈ ball (0 : S × U) δ := by
      rw [mem_ball,← hz₀,hz,hi₀]
      exact (hi s).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    intro s hs
    obtain ⟨L,hL,hl⟩ := hsec x _ (hsmall s)
    refine ⟨L,hL,fun u hu' => ?_⟩
    have h' := hl _ (hsmall u)
    rw [hz,Subtype.dist_eq,hval s hs,hval u hu'] at h'
    apply h'.trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    have h'' := (f s).ambient_le (f u)
    change dist (C.φ x (P (i s) 0)) (C.φ x (P (i u) 0)) ≤ _ at h''
    rw [hφ,hφ] at h''
    exact h''

end OneSided.BlockCharts
