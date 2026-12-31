module

public import OneSided.MalcevRepKernel

/-!
# Images under real completion

The image of the extension contains a uniform lattice as soon as the
discrete image has finite index. Conversely, a surjection of completions
sends compact representatives onto a compact set of representatives,
so the discrete image has finite index.
-/

@[expose] public section
noncomputable section
namespace OneSided.RealCompletion
open Set Function LogCoordinates

variable {Γ Δ : Type*} [Group Γ] [Group Δ] (C : RealCompletion Γ) (D : RealCompletion Δ)

section
variable {H V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group.IsNilpotent H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Q : GroupChart V H) (f : Γ →* H)

theorem extend_surjective_of_powers (j : Δ →* H)
    (hk : ∃ K : Set H, IsCompact K ∧ ∀ y, ∃ d, ∃ x ∈ K, j d * x = y)
    (hp : ∀ d, ∃ m : ℕ, 0 < m ∧ (j d)^m ∈ f.range) :
    Surjective (C.extend Q f) := by
  obtain ⟨L,hL⟩ := C.extension_linear Q f
  let U := LinearMap.range L.toLinearMap
  have h (d : Δ) : Q.Exp.symm (j d) ∈ U := by
    obtain ⟨m,hm,g,hg⟩ := hp d
    apply (U.smul_mem_iff (show (m:ℝ) ≠ 0 from by exact_mod_cast hm.ne')).mp
    refine ⟨C.chart.Exp.symm (C.i g),?_⟩
    change L _ = _
    apply Q.Exp.injective
    rw [← hL,Homeomorph.apply_symm_apply,C.extend_apply,hg,Q.exp_pow,
      Homeomorph.apply_symm_apply]
  intro y
  obtain ⟨v,hv⟩ := Q.log_span j hk U h (Q.Exp.symm y)
  exact ⟨C.chart.Exp v,by rw [hL, show L v = _ from hv, Homeomorph.apply_symm_apply]⟩

theorem extend_surjective
    (hk : ∃ K : Set H, IsCompact K ∧ ∀ y, ∃ d, ∃ x ∈ K, f d * x = y) :
    Surjective (C.extend Q f) :=
  C.extend_surjective_of_powers Q f f hk (fun d => ⟨1,one_pos,d,(pow_one _).symm⟩)

end

variable (f : Γ →* Δ)

/-- Finite index characterizes surjectivity on real completions. -/
theorem map_surjective_iff : Surjective (C.map D f) ↔ f.range.FiniteIndex := by
  constructor
  · intro h
    obtain ⟨K,hK,hrep⟩ := C.cover
    let F := C.map D f
    have hS := D.proper (hK.image F.continuous)
    apply Subgroup.finiteIndex_iff_finite_quotient.mpr
    apply Set.finite_univ_iff.mp
    apply (hS.image fun a => ((a⁻¹ : Δ) : Δ ⧸ f.range)).subset
    intro q _
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y,hy⟩ := h (D.i a⁻¹)
    obtain ⟨g,z,hz,rfl⟩ := hrep y
    rw [map_mul,C.map_apply] at hy
    refine ⟨(f g)⁻¹ * a⁻¹,⟨z,hz,?_⟩,?_⟩
    · change C.map D f z = _
      rw [map_mul,map_inv,← hy,inv_mul_cancel_left]
    · apply QuotientGroup.eq.mpr
      rw [inv_inv,mul_assoc,inv_mul_cancel,mul_one]
      exact f.range.inv_mem ⟨g,rfl⟩
  · intro h
    apply C.extend_surjective_of_powers D.chart (D.i.comp f) D.i D.cover
    intro a
    obtain ⟨n,hn,-,g,hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero_of_finite (H := f.range)) a
    exact ⟨n,hn,g,by rw [MonoidHom.comp_apply,hg,map_pow]⟩

theorem map_bijective_iff : Bijective (C.map D f) ↔ Finite f.ker ∧ f.range.FiniteIndex :=
  and_congr (C.map_injective_iff D f) (C.map_surjective_iff D f)

end OneSided.RealCompletion
