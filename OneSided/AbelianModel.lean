module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.DiscreteSubset

/-!
# The translation group (Section 8.4)

We isolate the linear, discrete and nilpotent parts of the proof. The passage
between the group and its Lie algebra uses explicit logarithm hypotheses.
-/

@[expose] public section

namespace OneSided
open Filter Topology

section Lattice
open scoped commutatorElement
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A discrete subgroup has no nonidentity points contracted to the identity
by an automorphism preserving the subgroup in forward time. Apply with
the inverse of the algebraic model. -/
theorem eq_one_of_discrete_contraction (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G))
    (T : G ≃* G) (hT : ∀ x ∈ Λ, T x ∈ Λ) {x : G} (hx : x ∈ Λ)
    (hc : Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 1)) : x = 1 := by
  obtain ⟨U, hU, hcap⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp hd 1 Λ.one_mem
  have h1 : (1 : G) ∈ U ∩ (Λ : Set G) := by rw [hcap]; exact Set.mem_singleton _
  obtain ⟨n, hn⟩ := (hc.eventually (hU.mem_nhds h1.1)).exists
  have hmem : T^[n] x ∈ Λ := by
    clear hn
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  have he : T^[n] x ∈ U ∩ (Λ : Set G) := ⟨hn, hmem⟩
  rw [hcap, Set.mem_singleton_iff] at he
  apply T.injective.iterate n
  exact he.trans ((Function.iterate_fixed (map_one T) n).symm)

/-- Apply discreteness to a group commutator. No uniform rate of contraction
and no closedness of the ambient subgroup are needed. -/
theorem lattice_commute_of_contraction (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G))
    (T : G ≃* G) (hT : ∀ x ∈ Λ, T x ∈ Λ) {x y : G} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hc : Tendsto (fun n : ℕ => T^[n] ⁅x, y⁆) atTop (𝓝 1)) :
    Commute x y := by
  apply commutatorElement_eq_one_iff_commute.mp
  refine eq_one_of_discrete_contraction Λ hd T hT ?_ hc
  rw [commutatorElement_def]
  exact Λ.mul_mem (Λ.mul_mem (Λ.mul_mem hx hy) (Λ.inv_mem hx)) (Λ.inv_mem hy)

end Lattice

section Nilpotent
open LieModule
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A nilpotent Lie algebra is abelian if a commuting subspace surjects
onto its abelianization. The subspace need not be an ideal. -/
theorem abelian_of_commuting_mod_derived [LieModule.IsNilpotent L L] (V : Submodule R L)
    (hspan : V ⊔ (lowerCentralSeries R L L 1).toSubmodule = ⊤)
    (hcomm : ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ = (0 : L)) :
    IsLieAbelian L := by
  let D := lowerCentralSeries R L L 1
  have decomp (x : L) : ∃ a ∈ V, ∃ b ∈ D, a + b = x := by
    have hx : x ∈ V ⊔ (lowerCentralSeries R L L 1).toSubmodule := by
      rw [hspan]
      exact Submodule.mem_top
    exact Submodule.mem_sup.mp hx
  have step : D ≤ ⁅(⊤ : LieIdeal R L), D⁆ := by
    change lowerCentralSeries R L L (0 + 1) ≤ _
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp x
    obtain ⟨c, hc, d, hd, rfl⟩ := decomp y
    rw [add_lie, lie_add, hcomm a ha c hc, zero_add, ← lie_skew b]
    exact add_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hd)
      (neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hb))
  have all (k : ℕ) : D ≤ lowerCentralSeries R L L k := by
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact le_top
    | succ k ih =>
      rw [lowerCentralSeries_succ]
      exact step.trans (LieSubmodule.mono_lie_right _ ih)
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent R L L
  exact (trivial_iff_lower_central_eq_bot R L L).mpr (eq_bot_iff.mpr ((all k).trans_eq hk))

end Nilpotent

section Logarithm
open LieModule
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L]

/-- The logarithms of a cocompact subgroup span modulo the derived algebra.
It suffices that every vector is a sum of a bounded representative, a
logarithm and a vector in the derived algebra. -/
theorem span_mod_derived_of_compact_representatives (S K : Set L) (hK : IsCompact K)
    (hcover : ∀ x : L, ∃ a ∈ K, ∃ b ∈ S, x - a - b ∈ lowerCentralSeries ℝ L L 1) :
    Submodule.span ℝ S ⊔ (lowerCentralSeries ℝ L L 1).toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨f, hfx, hker⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨B, hB⟩ := (hK.image f.continuous_of_finiteDimensional).bddAbove
  obtain ⟨a, ha, b, hb, hd⟩ := hcover (((B + 1) / f x) • x)
  have fb : f b = 0 := (le_sup_left.trans hker) (Submodule.subset_span hb)
  have fd : f (((B + 1) / f x) • x - a - b) = 0 := (le_sup_right.trans hker) hd
  rw [map_sub, map_sub, fb, sub_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx,
    sub_eq_zero] at fd
  exact (lt_add_one B).not_ge (fd.trans_le (hB ⟨a, ha, rfl⟩))

/-- From contracting commutators to an abelian Lie algebra. We supply the
logarithm identities used here explicitly, including commutation of logarithms
for commuting elements. The compact set is in the group. -/
theorem abelian_model_of_lattice [LieModule.IsNilpotent L L]
    {G : Type*} [Group G] [TopologicalSpace G] (Λ : Subgroup G)
    (hd : IsDiscrete (Λ : Set G)) (T : G ≃* G) (hT : ∀ x ∈ Λ, T x ∈ Λ)
    (logG : G → L) (hsurj : Function.Surjective logG) (hcont : Continuous logG)
    (hmul : ∀ x y, logG (x * y) - logG x - logG y ∈ lowerCentralSeries ℝ L L 1)
    (hcomm : ∀ x y, Commute x y → ⁅logG x, logG y⁆ = (0 : L))
    (hcompact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ a ∈ K, ∃ b ∈ Λ, a * b = x)
    (hc : ∀ x ∈ Λ, ∀ y ∈ Λ,
      Tendsto (fun n : ℕ => T^[n] (x * y * x⁻¹ * y⁻¹)) atTop (𝓝 1)) :
    IsLieAbelian L := by
  obtain ⟨K, hK, hcover⟩ := hcompact
  apply abelian_of_commuting_mod_derived (Submodule.span ℝ (logG '' (Λ : Set G)))
  · apply span_mod_derived_of_compact_representatives _ _ (hK.image hcont)
    intro X
    obtain ⟨x, rfl⟩ := hsurj X
    obtain ⟨a, ha, b, hb, rfl⟩ := hcover x
    exact ⟨logG a, ⟨a, ha, rfl⟩, logG b, ⟨b, hb, rfl⟩, hmul a b⟩
  intro x hx y hy
  refine Submodule.span_induction₂ (p := fun v w _ _ => ⁅v, w⁆ = (0 : L))
    ?_ (fun _ _ => zero_lie _) (fun _ _ => lie_zero _) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨x, hx', rfl⟩ ⟨y, hy', rfl⟩
    exact hcomm x y (lattice_commute_of_contraction Λ hd T hT hx' hy' (hc x hx' y hy'))
  · intro a b c _ _ _ ha hb
    rw [add_lie, ha, hb, add_zero]
  · intro a b c _ _ _ hb hc'
    rw [lie_add, hb, hc', add_zero]
  · intro r a b _ _ h
    rw [smul_lie, h, smul_zero]
  · intro r a b _ _ h
    rw [lie_smul, h, smul_zero]

end Logarithm

section Spectrum
open Module Module.End
variable {𝕜 L : Type*} [NormedField 𝕜] [LieRing L] [LieAlgebra 𝕜 L]

/-- Equivariance carries a bracket of generalized eigenvectors to the
generalized eigenspace at the product. This includes arbitrary Jordan blocks.
The two inductions decrease the heights in the respective Jordan filtrations. -/
theorem bracket_mem_product_eigenspace (T : End 𝕜 L)
    (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) {α β : 𝕜} {x y : L}
    (hx : x ∈ T.maxGenEigenspace α) (hy : y ∈ T.maxGenEigenspace β) :
    ⁅x, y⁆ ∈ T.maxGenEigenspace (α * β) := by
  obtain ⟨m, hm⟩ := (T.mem_maxGenEigenspace α x).mp hx
  clear hx
  induction m generalizing x y with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hm
    rw [hm, zero_lie]
    exact zero_mem _
  | succ m ih =>
    obtain ⟨n, hn⟩ := (T.mem_maxGenEigenspace β y).mp hy
    clear hy
    induction n generalizing y with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hn
      rw [hn, lie_zero]
      exact zero_mem _
    | succ n jh =>
      have hTy : T y ∈ T.maxGenEigenspace β :=
        mapsTo_genEigenspace_of_comm (Commute.refl T) β ⊤
          ((T.mem_maxGenEigenspace β y).mpr ⟨n + 1, hn⟩)
      rw [pow_succ, mul_apply_eq_comp] at hm hn
      have h₁ := ih hTy hm
      have h₂ := jh hn
      have step : (T - (α * β) • 1) ⁅x, y⁆ ∈ T.maxGenEigenspace (α * β) := by
        have he : (T - (α * β) • 1) ⁅x, y⁆ =
            ⁅(T - α • 1) x, T y⁆ + α • ⁅x, (T - β • 1) y⁆ := by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hT,
            sub_lie, smul_lie, lie_sub, lie_smul, smul_sub, mul_smul]
          abel
        rw [he]
        exact add_mem h₁ (Submodule.smul_mem _ α h₂)
      obtain ⟨k, hk⟩ := (T.mem_maxGenEigenspace _ _).mp step
      exact (T.mem_maxGenEigenspace _ _).mpr ⟨k + 1, by rw [pow_succ, mul_apply_eq_comp]; exact hk⟩

private theorem product_modulus_gt_one {a b r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ha : a = r ∨ 1 < a) (hb : b = r ∨ 1 < b)
    (hab : a * b = r ∨ 1 < a * b) : 1 < a * b := by
  refine hab.resolve_left ?_
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (mul_lt_of_lt_one_right hr hr').ne
  · exact (lt_mul_of_one_lt_right hr hb).ne'
  · exact (lt_mul_of_one_lt_left hr ha).ne'
  · exact (hr'.trans (one_lt_mul_of_lt_of_le ha hb.le)).ne'

/-- For a hyperbolic bracket-preserving map over an algebraically closed
normed field, a common stable modulus forces the entire derived algebra into
the sum of the unstable generalized eigenspaces. -/
theorem derived_le_unstable_of_single_modulus [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 L]
    (T : End 𝕜 L) (hT : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hspec : ∀ α : 𝕜, T.HasEigenvalue α → ‖α‖ = r ∨ 1 < ‖α‖) :
    (LieModule.lowerCentralSeries 𝕜 L L 1).toSubmodule ≤
      ⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, T.maxGenEigenspace α := by
  let U := ⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, T.maxGenEigenspace α
  have classify (α : 𝕜) (x : L) (hx : x ∈ T.maxGenEigenspace α) (hne : x ≠ 0) :
      ‖α‖ = r ∨ 1 < ‖α‖ := by
    apply hspec α
    apply HasUnifEigenvalue.lt (k := ⊤) zero_lt_one
    intro hbot
    change T.maxGenEigenspace α = ⊥ at hbot
    rw [hbot, Submodule.mem_bot] at hx
    exact hne hx
  have decomp (x : L) : x ∈ ⨆ α, T.maxGenEigenspace α := by
    rw [iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  rw [show (1 : ℕ) = 0 + 1 from rfl, LieModule.lowerCentralSeries_succ,
    LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span']
  apply Submodule.span_le.mpr
  rintro _ ⟨x, _, y, _, rfl⟩
  change ⁅x, y⁆ ∈ U
  refine Submodule.iSup_induction _ (motive := fun a => ⁅a, y⁆ ∈ U) (decomp x) ?_ ?_ ?_
  · intro α x hx
    refine Submodule.iSup_induction _ (motive := fun b => ⁅x, b⁆ ∈ U) (decomp y) ?_ ?_ ?_
    · intro β y hy
      by_cases h : ⁅x, y⁆ = (0 : L)
      · rw [h]; exact zero_mem _
      have hx' : x ≠ 0 := fun e => h (by rw [e, zero_lie])
      have hy' : y ≠ 0 := fun e => h (by rw [e, lie_zero])
      have hxy := bracket_mem_product_eigenspace T hT hx hy
      have prod := classify _ _ hxy h
      rw [norm_mul] at prod
      have hu : 1 < ‖α * β‖ := by
        rw [norm_mul]
        exact product_modulus_gt_one hr hr' (classify _ _ hx hx') (classify _ _ hy hy') prod
      exact Submodule.mem_iSup_of_mem (α * β) (Submodule.mem_iSup_of_mem hu hxy)
    · rw [lie_zero]; exact zero_mem _
    · intro a b ha hb
      rw [lie_add]; exact add_mem ha hb
  · rw [zero_lie]; exact zero_mem _
  · intro a b ha hb
    rw [add_lie]; exact add_mem ha hb

end Spectrum

section Assembly
open LieModule
variable {L G : Type*} [LieRing L] [LieAlgebra ℝ L] [Group G]

/-- Additivity of the logarithm modulo the derived algebra suffices to put
every commutator logarithm in that algebra. -/
theorem log_commutator_mem_derived (logG : G → L)
    (hmul : ∀ x y, logG (x * y) - logG x - logG y ∈ lowerCentralSeries ℝ L L 1)
    (x y : G) : logG (x * y * x⁻¹ * y⁻¹) ∈ lowerCentralSeries ℝ L L 1 := by
  have h := hmul (x * y * x⁻¹ * y⁻¹) (y * x)
  rw [show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by simp [mul_assoc]] at h
  have hd := sub_mem (sub_mem (hmul x y) (hmul y x)) h
  convert hd using 1
  abel

/-- Section 8.4 in logarithmic coordinates. The complexified derivative is
`A`, and `T` acts in inverse time on the group. The analytic link required
here is contraction under `T` for points whose logarithms are unstable
for `A`. The spectral argument and the discrete lattice argument together
then force the real nilpotent Lie algebra to be abelian. -/
theorem abelian_model_of_single_modulus
    [TopologicalSpace G] [LieModule.IsNilpotent L L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L]
    {𝕜 M : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜] [LieRing M] [LieAlgebra ℝ M]
    [LieAlgebra 𝕜 M] [FiniteDimensional 𝕜 M] (ι : L →ₗ⁅ℝ⁆ M)
    (A : Module.End 𝕜 M) (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hspec : ∀ α : 𝕜, A.HasEigenvalue α → ‖α‖ = r ∨ 1 < ‖α‖)
    (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G)) (T : G ≃* G)
    (hT : ∀ x ∈ Λ, T x ∈ Λ)
    (logG : G → L) (hsurj : Function.Surjective logG) (hcont : Continuous logG)
    (hmul : ∀ x y, logG (x * y) - logG x - logG y ∈ lowerCentralSeries ℝ L L 1)
    (hcomm : ∀ x y, Commute x y → ⁅logG x, logG y⁆ = (0 : L))
    (hcompact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ a ∈ K, ∃ b ∈ Λ, a * b = x)
    (hunstable : ∀ g, ι (logG g) ∈ (⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, A.maxGenEigenspace α) →
      Tendsto (fun n : ℕ => T^[n] g) atTop (𝓝 1)) :
    IsLieAbelian L := by
  refine abelian_model_of_lattice Λ hd T hT logG hsurj hcont hmul hcomm hcompact ?_
  intro x _ y _
  apply hunstable
  apply derived_le_unstable_of_single_modulus A hA hr hr' hspec
  have h := log_commutator_mem_derived logG hmul x y
  have hreal := LieIdeal.map_lowerCentralSeries_le (f := ι) 1 (LieIdeal.mem_map h)
  change ι _ ∈ (lowerCentralSeries 𝕜 M M 1 : Set M)
  rw [coe_lowerCentralSeries_eq_int 𝕜 M M, ← coe_lowerCentralSeries_eq_int ℝ M M]
  exact hreal

end Assembly
end OneSided
