module

public import OneSided.VectorModelNormalizer

/-!
# Rigidity of continuous extensions from a uniform lattice

If two powers remain at bounded left distance, project their difference
to each central layer. A nonzero component would grow linearly, contrary
to compactness. Applying this to two extensions agreeing on the lattice
proves their uniqueness.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Set Function

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (P : GroupChart W G)

theorem bounded_mod {U : Submodule ℝ W} {x : W} {K : Set G} (hK : IsCompact K)
    (h : ∀ k : ℕ, ∃ y ∈ K, P.Exp.symm y - (k : ℝ) • x ∈ U) : x ∈ U := by
  by_contra hx
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hx
  have cf : Continuous (fun y => f (P.Exp.symm y)) :=
    f.toContinuousLinearMap.continuous.comp P.Exp.symm.continuous
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (B / ‖f x‖)
  obtain ⟨y,hy,he⟩ := h n
  have hz := LinearMap.mem_ker.mp (hker he)
  rw [map_sub, map_smul, sub_eq_zero] at hz
  have hb := hB y hy
  rw [hz, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hf)).mp hn).not_ge hb

include P in
theorem equal_of_compact_powers [Group.IsNilpotent G] (x y : G)
    {K : Set G} (hK : IsCompact K) (h : ∀ k : ℕ, (x^k)⁻¹ * y^k ∈ K) : x = y := by
  let d := x⁻¹ * y
  obtain ⟨r,hr⟩ := Group.IsNilpotent.nilpotent G
  have hr' : d ∈ centerStep G r := by simp [centerStep, hr]
  clear hr
  induction r with
  | zero => exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp hr')
  | succ r ih =>
    have hc := (cp_central.mp hr' x).symm
    have he (k : ℕ) : cp G r ((x^k)⁻¹ * y^k) = cp G r (d^k) := by
      have hy : cp G r y = cp G r x * cp G r d := by rw [← map_mul]; simp [d]
      rw [map_mul, map_inv, map_pow, map_pow, hy, hc.mul_pow, inv_mul_cancel_left, map_pow]
    apply ih
    rw [← P.Exp.apply_symm_apply d, P.mem_centerStep]
    apply P.bounded_mod hK
    intro k
    refine ⟨_, h k, (P.linearCosets r _ _).mp ?_⟩
    rw [P.exp_pow, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, he]

include P in
theorem extensions_unique [IsTopologicalGroup G] [Group.IsNilpotent G]
    {H : Type*} [Group H] (i : H →* G)
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)
    (A B : G ≃ₜ* G) (heq : ∀ n, A (i n) = B (i n)) : A = B := by
  obtain ⟨K,hK,h⟩ := hk
  have hs := hK.image (show Continuous (fun x => (A x)⁻¹ * B x)
    from A.toHomeomorph.continuous.inv.mul B.toHomeomorph.continuous)
  ext x
  apply P.equal_of_compact_powers _ _ hs
  intro k
  obtain ⟨n,z,hz,he⟩ := h (x^k)
  refine ⟨z,hz,?_⟩
  rw [← map_pow A, ← map_pow B, ← he, map_mul A, map_mul B]
  simp [heq, mul_assoc]

end OneSided.LogCoordinates.GroupChart
