module

public import OneSided.RegularCharts
public import OneSided.PointwiseTangent

/-!
# Good lengths on the original system and charts for a power

Successive good blocks give arbitrarily long good blocks at a fixed
point. Completing a block to a multiple of the chosen power costs at
most one bounded end segment. Neither argument requires a continuous
choice of stable subspaces.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set Module
namespace OneSided.stableSpace

private theorem condition_nonneg {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) :
    0 ≤ FiberCocycle.condition A := mul_nonneg (norm_nonneg _) (norm_nonneg _)

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

/-- One positive length may be selected independently at each point
for each requested upper bound on the exponent. -/
def LocalLengths (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) : Prop :=
  ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
    Real.log (FiberCocycle.condition (restriction hf hi n x)) < ε * n

theorem LocalLengths.long (h : LocalLengths hf hi) (x : M) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ n : ℕ, k < n ∧ FiberCocycle.condition (restriction hf hi n x) ≤ Real.exp (ε*n) := by
  have good (y) : ∃ n : ℕ, 0 < n ∧
      FiberCocycle.condition (restriction hf hi n y) ≤ Real.exp (ε*n) := by
    obtain ⟨n,hn,hu⟩ := h y ε hε
    refine ⟨n,hn,?_⟩
    rcases lt_or_ge 0 (FiberCocycle.condition (restriction hf hi n y)) with hp | hp
    · exact ((Real.log_lt_iff_lt_exp hp).mp hu).le
    exact hp.trans (Real.exp_pos _).le
  induction k with
  | zero => exact good x
  | succ k ih =>
    obtain ⟨n,hn,hb⟩ := ih
    obtain ⟨m,hm,hc⟩ := good (f^[n] x)
    refine ⟨m+n,by omega,?_⟩
    rw [Nat.cast_add,mul_add,Real.exp_add]
    exact (condition_add hf hi m n x).trans
      (mul_le_mul hc hb (condition_nonneg _) (Real.exp_pos _).le)

variable [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

theorem localLengths_of_liminf
    (h : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (restriction hf hi n x)) / n) atTop = 0) :
    LocalLengths hf hi := by
  intro x ε hε
  let : Nonempty M := ⟨x⟩
  obtain ⟨b,hb⟩ := limit_exists hc hd hf hi
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      Real.log (FiberCocycle.condition (restriction hf hi n x)) / n) := by
    apply isBoundedUnder_of_eventually_le (a := b+1)
    filter_upwards [hb.eventually_lt_const (lt_add_one b)] with n hn
    apply le_trans _ hn.le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hp : 0 ≤ FiberCocycle.condition (restriction hf hi n x) :=
      condition_nonneg _
    rcases hp.eq_or_lt with hp' | hp'
    · rw [← hp',Real.log_zero]
      exact log_Ks_nonneg hc hd n
    exact Real.log_le_log hp' (le_Ks hc hd n x)
  obtain ⟨n,hb,hn⟩ := ((frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge
    ((h x).trans_lt hε)).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨n,hn,(div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hb⟩

private theorem complete_block (h : LocalLengths hf hi) (x : M)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ, 0 < i ∧ FiberCocycle.condition (restriction hf hi (N*i) x) < Real.exp (ε*i) := by
  let δ := (ε/4) / N
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := div_pos (by positivity) hp
  obtain ⟨L,hL⟩ := ((Set.finite_Iic N).image (fun m => Real.log (Ks hf hi m))).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt (L/δ)
  obtain ⟨n,hn,hb⟩ := h.long x hδ k
  let i := n / N + 1
  let m := N - n % N
  have hm : m ≤ N := Nat.sub_le _ _
  have he : m+n = N*i := by
    unfold i m
    rw [Nat.mul_add,Nat.mul_one]
    have h₁ := Nat.mod_add_div n N
    have h₂ := Nat.mod_lt n hN
    omega
  have hd' : Real.log (Ks hf hi m) ≤ δ*n := by
    have hu : Real.log (Ks hf hi m) ≤ L := hL (mem_image_of_mem _ (mem_Iic.mpr hm))
    exact hu.trans (((div_lt_iff₀ hδ).mp (hk.trans (Nat.cast_lt.mpr hn))).le.trans_eq (mul_comm _ _))
  have hc' : FiberCocycle.condition (restriction hf hi m (f^[n] x)) ≤ Real.exp (δ*n) := by
    apply (le_Ks hc hd m _).trans
    rcases lt_or_ge 0 (Ks hf hi m) with hu | hu
    · exact (Real.log_le_iff_le_exp hu).mp hd'
    exact hu.trans (Real.exp_pos _).le
  have ht : δ * n ≤ ε/4*i := by
    have hu : n ≤ N*i := by omega
    have hv := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu) hδ.le
    rw [Nat.cast_mul,← mul_assoc,show δ * N = ε/4 from div_mul_cancel₀ _ hp.ne'] at hv
    exact hv
  have hi' : 0 < i := Nat.succ_pos _
  refine ⟨i,hi',?_⟩
  rw [← he]
  apply ((condition_add hf hi m n x).trans
    (mul_le_mul hc' hb (condition_nonneg _) (Real.exp_pos _).le)).trans_lt
  rw [← Real.exp_add,Real.exp_lt_exp]
  linarith only [ht,mul_pos hε (Nat.cast_pos (α := ℝ) |>.mpr hi')]


/-- Good lengths for the derivative of a diffeomorphism transfer to
the actual stable restriction for every positive power. -/
theorem LocalLengths.power (h : LocalLengths hf hi) {N : ℕ} (hN : 0 < N) :
    LocalLengths (f := OneSided.power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) := by
  intro x ε hε
  obtain ⟨n,hn,hb⟩ := complete_block hc hd h x hN hε
  let A := restriction hf hi (N*n) x
  let T := restriction (f := OneSided.power f N) (BlockCharts.mdiff_iterate I hf N)
    (BlockCharts.mdiff_iterate I hi N) n x
  have hle : FiberCocycle.condition T ≤ FiberCocycle.condition A := by
    apply (FiberCocycle.condition_le_iff_stretch T (condition_nonneg A)).mpr
    intro u v
    have hv (w : stableSpace I (OneSided.power f N) x) : w.val ∈ stableSpace I f x := by
      rw [← power_eq hc hN]
      exact w.property
    have hu := (FiberCocycle.condition_le_iff_stretch A (condition_nonneg A)).mp
      le_rfl ⟨u.val,hv u⟩ ⟨v.val,hv v⟩
    change ‖mfderiv I I (f^[N*n]) x u.val‖ * ‖v.val‖ ≤
      FiberCocycle.condition A * (‖u.val‖ * ‖mfderiv I I (f^[N*n]) x v.val‖) at hu
    have he (w : TangentSpace I x) :
        ‖mfderiv I I (f^[N*n]) x w‖ = ‖mfderiv I I ((f^[N])^[n]) x w‖ := by
      rw [iterate_mul]
    rw [he,he] at hu
    exact hu
  refine ⟨n,hn,?_⟩
  change Real.log (FiberCocycle.condition T) < ε*n
  rcases (condition_nonneg T).eq_or_lt with ht | ht
  · rw [← ht,Real.log_zero]
    exact mul_pos hε (Nat.cast_pos.mpr hn)
  exact (Real.log_lt_iff_lt_exp ht).mpr (hle.trans_lt hb)

end OneSided.stableSpace

namespace OneSided.BlockCharts.RegularCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {J : M → M → E ≃ₗᵢ[ℝ] E}

theorem equation11_of_local_lengths {B : BlockCharts f E V}
    (hc : B.RegularCharts I) (G : B.HolderChords J) (hm : B.HorizontalNorm I)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (h : stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) := by
  have m := B.horizontal_of_tangent I hc.center hm
  let D := G.settings m
  have hd := fun z => (hc.center z).mdifferentiableAt one_ne_zero
  obtain ⟨_,_,hb⟩ := B.tangent_lower hd (D.uniform_horizontal G)
  have hs := B.tangent_onto hd
  apply (B.equation11_iff_stable _ _ hd hm hs hb).mpr
  apply (B.equation11_iff J D.regular).mp
  apply D.derivative.equation11_iff_local_lengths.mpr
  intro x ε hε
  obtain ⟨n,hn,hu⟩ := h x ε hε
  rw [B.condition_restriction _ _ hd hm hs hb,B.stableDerivative_eq] at hu
  exact ⟨n,hn,hu⟩

variable {N : ℕ} (hN : 0 < N) {B : BlockCharts (power f N) E V}
    (hc : B.RegularCharts I) (G : B.HolderChords J) (hm : B.HorizontalNorm I)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include hN hc G hm hf hi

/-- Both the local test and the resulting uniform limit concern f,
whereas the local charts are supplied for a positive power of f. -/
theorem equation11_of_lengths_power
    (h : stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) := by
  apply (stableSpace.equation11_iff_power hf hi hN).mpr
  exact hc.equation11_of_local_lengths G hm (hf.iterate N) (hi.iterate N)
    (h.power hf hi hN)

theorem transitive_of_lengths_power
    (h : stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Transitive f :=
  transitive_of_power (f := f) (N := N) (C := B) hN hc G hm hf hi
    (equation11_of_lengths_power (f := f) (N := N) (B := B) hN hc G hm hf hi h)

theorem transitive_of_liminf_power
    (h : ∀ x : M, liminf (fun n : ℕ => Real.log (FiberCocycle.condition
      (stableSpace.restriction (hf.mdifferentiable one_ne_zero)
        (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) : Transitive f :=
  transitive_of_lengths_power (f := f) (N := N) (B := B) hN hc G hm hf hi
    (stableSpace.localLengths_of_liminf hf hi h)

theorem mixing_of_lengths_power
    (h : stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Mixing f :=
  mixing_of_power (f := f) (N := N) (C := B) hN hc G hm hf hi
    (equation11_of_lengths_power (f := f) (N := N) (B := B) hN hc G hm hf hi h)

theorem mixing_of_liminf_power
    (h : ∀ x : M, liminf (fun n : ℕ => Real.log (FiberCocycle.condition
      (stableSpace.restriction (hf.mdifferentiable one_ne_zero)
        (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) : Mixing f :=
  mixing_of_lengths_power (f := f) (N := N) (B := B) hN hc G hm hf hi
    (stableSpace.localLengths_of_liminf hf hi h)

end OneSided.BlockCharts.RegularCharts
