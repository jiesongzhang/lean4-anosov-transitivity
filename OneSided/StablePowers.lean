module

public import OneSided.StableRestriction
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Positive iterates of the actual stable derivative

On a compact Riemannian manifold with continuous tangent metric, a
continuously differentiable map has bounded tangent norm. Thus decay
along multiples of a positive integer implies decay at every time.
The contracting subspaces are the same for the map and its iterate,
so the stable distortion of the iterate is exactly a subsequence of
the original distortion and equation (1.1) passes to the iterate.
-/

@[expose] public section

open Bundle Filter Function Manifold Topology Set
open scoped NNReal ContDiff

namespace OneSided.stableSpace

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]

section Bound

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
private theorem local_bound {g : M → M} (hg : ContMDiff I I 1 g) (x : M) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖mfderiv I I g y‖ ≤ C := by
  let P := trivializationAt W (TangentSpace I) x
  let Q := trivializationAt W (TangentSpace I) (g x)
  let F := inTangentCoordinates I I id g (mfderiv I I g) x
  have hc : ContinuousAt F x := ((hg x).mfderiv_const (m := 0) (by simp)).continuousAt
  have hF : ∀ᶠ y in 𝓝 x, ‖F y‖ < ‖F x‖ + 1 :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨A,hA,h₁⟩ := eventually_norm_trivializationAt_lt W (TangentSpace I) x
  obtain ⟨B,hB,h₂⟩ := eventually_norm_symmL_trivializationAt_lt W (TangentSpace I) (g x)
  have hx : P.baseSet ∈ 𝓝 x := P.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  have hy : Q.baseSet ∈ 𝓝 (g x) :=
    Q.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _)
  have hgc := hg.continuous.tendsto x
  refine ⟨B * ((‖F x‖ + 1) * A),?_⟩
  filter_upwards [h₁,hgc.eventually h₂,hF,hx,hgc.eventually hy] with y hp hq hd hpy hqy
  have he : mfderiv I I g y = Q.symmL ℝ (g y) ∘L F y ∘L P.continuousLinearMapAt ℝ y := by
    ext v
    change mfderiv I I g y v = Q.symmL ℝ (g y) (Q.continuousLinearMapAt ℝ (g y)
      (mfderiv I I g y (P.symmL ℝ y (P.continuousLinearMapAt ℝ y v))))
    rw [P.symmL_continuousLinearMapAt hpy,Q.symmL_continuousLinearMapAt hqy]
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hq.le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd.le hp.le (norm_nonneg _) (by positivity))) (norm_nonneg _) hB.le)

/-- No choice of a global frame is required for the uniform tangent bound. -/
theorem uniform_bound [CompactSpace M] {g : M → M} (hg : ContMDiff I I 1 g) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, ‖mfderiv I I g x‖ ≤ K := by
  let S (r : ℝ) := interior {x | ‖mfderiv I I g x‖ ≤ r}
  have hS : Monotone S := fun _ _ h => interior_mono fun _ hx => le_trans hx h
  have hcover : univ ⊆ ⋃ r, S r := by
    intro x _
    obtain ⟨r,hr⟩ := local_bound hg x
    exact mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr hr⟩
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover S (fun _ => isOpen_interior)
    hcover hS.directed_le
  exact ⟨max 1 r,le_max_left _ _,fun x =>
    (show ‖mfderiv I I g x‖ ≤ r from interior_subset (hr (mem_univ x))).trans (le_max_right _ _)⟩

end Bound

variable {f : M ≃ₜ M} {N : ℕ}

private theorem multiple (hN : 0 < N) : Tendsto (fun n => N * n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id

/-- One common bound on one derivative controls all intermediate times. -/
theorem iterate_bound (hf : MDifferentiable I I f) {K : ℝ}
    (hK : 1 ≤ K) (hb : ∀ x, ‖mfderiv I I f x‖ ≤ K)
    (x : M) (n : ℕ) (v : TangentSpace I x) :
    ‖mfderiv I I (f^[n]) x v‖ ≤ K^n * ‖v‖ := by
  induction n with
  | zero => simp [mfderiv_id]; exact le_rfl
  | succ n ih =>
    rw [iterate_succ',mfderiv_comp_apply x (hf _) (BlockCharts.mdiff_iterate I hf n _),
      pow_succ',mul_assoc]
    exact ((mfderiv I I f _).le_opNorm _).trans
      (mul_le_mul (hb _) ih (norm_nonneg _) (zero_le_one.trans hK))

theorem power_eq_of_bound (hf : MDifferentiable I I f) {K : ℝ}
    (hK : 1 ≤ K) (hb : ∀ x, ‖mfderiv I I f x‖ ≤ K)
    (hN : 0 < N) : stableSpace I (power f N) = stableSpace I f := by
  funext x
  apply Submodule.ext
  intro v
  change Tendsto (fun k : ℕ => ‖mfderiv I I ((⇑f)^[N]^[k]) x v‖) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => ‖mfderiv I I (f^[k]) x v‖) atTop (𝓝 0)
  have hi : (fun k : ℕ => ‖mfderiv I I ((⇑f)^[N]^[k]) x v‖) =
      fun k : ℕ => ‖mfderiv I I (f^[N*k]) x v‖ := by
    funext k
    rw [iterate_mul]
  rw [hi]
  refine ⟨fun h => ?_,fun h => h.comp (multiple hN)⟩
  have hd : Tendsto (fun n => n / N) atTop atTop := by
    refine tendsto_atTop.mpr (fun k => ?_)
    exact (eventually_ge_atTop (k*N)).mono fun _ hn => (Nat.le_div_iff_mul_le hN).mpr hn
  have ht := (h.comp hd).const_mul (K^N)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => ?_)
  have hstep (k r : ℕ) (hr : r ≤ N) :
      ‖mfderiv I I (f^[r+N*k]) x v‖ ≤ K^N * ‖mfderiv I I (f^[N*k]) x v‖ := by
    rw [iterate_add,mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hf r _)
      (BlockCharts.mdiff_iterate I hf (N*k) _)]
    exact (iterate_bound hf hK hb _ _ _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hr) (norm_nonneg _))
  have he := hstep (n/N) (n%N) (Nat.mod_lt n hN).le
  rw [Nat.mod_add_div] at he
  exact he

private theorem same_condition {x : M} {g g' : M → M}
    {S S' : ∀ a : M, Submodule ℝ (TangentSpace I a)}
    (hg : g = g') (hs : S = S')
    (A : S x ≃L[ℝ] S (g x)) (B : S' x ≃L[ℝ] S' (g' x))
    (ha : ∀ v : S x, (A v).val = mfderiv I I g x v.val)
    (hb : ∀ v : S' x, (B v).val = mfderiv I I g' x v.val) :
    FiberCocycle.condition A = FiberCocycle.condition B := by
  subst g'
  subst S'
  apply congrArg FiberCocycle.condition
  ext v
  exact (ha v).trans (hb v).symm

variable {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

theorem Ks_power_of_bound (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    {K : ℝ} (hK : 1 ≤ K) (hb : ∀ x, ‖mfderiv I I f x‖ ≤ K) (hN : 0 < N) (n : ℕ) :
    Ks (f := power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) n = Ks hf hi (N*n) := by
  apply iSup_congr
  intro x
  exact same_condition (I := I) (x := x) (g := (⇑(power f N))^[n]) (g' := f^[N*n])
    (iterate_mul (⇑f) N n).symm (power_eq_of_bound hf hK hb hN) _ _ (fun _ => rfl) (fun _ => rfl)

theorem Equation11.power_of_bound (h : Equation11 hf hi)
    {K : ℝ} (hK : 1 ≤ K) (hb : ∀ x, ‖mfderiv I I f x‖ ≤ K) (hN : 0 < N) :
    Equation11 (f := power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) := by
  unfold Equation11 at h ⊢
  have he := (h.comp (multiple hN)).const_mul (N : ℝ)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Ks_power_of_bound hf hi hK hb hN,Nat.cast_mul]
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hN' := Nat.cast_pos (α := ℝ) |>.mpr hN
  field_simp

variable [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]

/-- Contracting tangent subspaces are invariant under taking positive powers. -/
theorem power_eq (hc : ContMDiff I I 1 f) (hN : 0 < N) :
    stableSpace I (power f N) = stableSpace I f := by
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  exact power_eq_of_bound (hc.mdifferentiable one_ne_zero) hK hb hN

theorem Ks_power (hc : ContMDiff I I 1 f) (hi : MDifferentiable I I f.symm)
    (hN : 0 < N) (n : ℕ) :
    Ks (f := power f N) ((hc.iterate N).mdifferentiable one_ne_zero)
      (BlockCharts.mdiff_iterate I hi N) n = Ks (hc.mdifferentiable one_ne_zero) hi (N*n) := by
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  exact Ks_power_of_bound (hc.mdifferentiable one_ne_zero) hi hK hb hN n

/-- The actual stable derivative of a positive iterate satisfies equation
(1.1) whenever the original stable derivative does. -/
theorem Equation11.power (h : Equation11 hf hi) (hc : ContMDiff I I 1 f) (hN : 0 < N) :
    Equation11 (f := power f N) (BlockCharts.mdiff_iterate I hf N)
      (BlockCharts.mdiff_iterate I hi N) := by
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  exact h.power_of_bound hK hb hN

end OneSided.stableSpace

namespace OneSided

open stableSpace

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {N : ℕ}

theorem StableRate.power_of_bound (h : StableRate I f) (hf : MDifferentiable I I f)
    {K : ℝ} (hK : 1 ≤ K) (hb : ∀ x, ‖mfderiv I I f x‖ ≤ K) (hN : 0 < N) :
    StableRate I (power f N) := by
  intro ε hε
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht : Tendsto (fun n => N*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
  filter_upwards [ht.eventually (h _ (div_pos hε hN'))] with n hn
  intro x u hu v hv
  change u ∈ stableSpace I (power f N) x at hu
  change v ∈ stableSpace I (power f N) x at hv
  rw [power_eq_of_bound hf hK hb hN] at hu hv
  have he := hn x u hu v hv
  rw [iterate_mul,Nat.cast_mul,← mul_assoc (ε / (N:ℝ)),div_mul_cancel₀ _ hN'.ne'] at he
  exact he

/-- The equivalent stretching formulation also passes to powers, without
any assumption on the derivative of the inverse. -/
theorem StableRate.power [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (h : StableRate I f) (hc : ContMDiff I I 1 f) (hN : 0 < N) :
    StableRate I (power f N) := by
  obtain ⟨K,hK,hb⟩ := uniform_bound hc
  exact h.power_of_bound (hc.mdifferentiable one_ne_zero) hK hb hN

end OneSided
