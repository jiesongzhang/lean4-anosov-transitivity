module

public import OneSided.MalcevRepFunctor

/-!
# Kernels under real completion

For a homomorphism of discrete groups, the kernel maps cocompactly
into the kernel of the induced real homomorphism. Indeed, a compact
set of representatives in the source projects to a compact set in the
target, containing only finitely many lattice points. Correcting by
representatives of this finite set suffices.
-/

@[expose] public section
noncomputable section
namespace OneSided.RealCompletion
open Set Function
open scoped Pointwise

variable {Γ Δ H : Type*} [Group Γ] [Group Δ] [Group H]

theorem finite_preimage (f : Γ →* H) (hfin : Finite f.ker)
    {s : Set H} (hs : s.Finite) : (f ⁻¹' s).Finite := by
  apply hs.preimage'
  intro y _
  by_cases hy : y ∈ f.range
  · obtain ⟨a,rfl⟩ := hy
    apply ((Set.finite_univ (α := f.ker)).image (fun k => a * k.val)).subset
    intro x hx
    have he : f x = f a := hx
    have hk : a⁻¹ * x ∈ f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
    exact ⟨⟨_,hk⟩,Set.mem_univ _,mul_inv_cancel_left _ _⟩
  · exact Set.finite_empty.subset fun x hx => (hy ⟨x,hx⟩).elim

variable (C : RealCompletion Γ) (D : RealCompletion Δ)

theorem proper {K : Set C.G} (hK : IsCompact K) : (C.i ⁻¹' K).Finite := by
  have : T2Space C.G := C.chart.Exp.symm.isEmbedding.t2Space
  have : DiscreteTopology C.i.range := isDiscrete_iff_discreteTopology.mp C.discrete
  have hc : IsClosed (C.i.range : Set C.G) := Subgroup.isClosed_of_discreteTopology
  have hs := (hK.inter_left hc).finite (C.discrete.mono inter_subset_left)
  exact (finite_preimage C.i C.finite hs).subset (fun x hx => ⟨⟨x,rfl⟩,hx⟩)

variable (f : Γ →* Δ)

theorem ker_cover :
    ∃ B : Set C.G, IsCompact B ∧ ∀ y : C.G, C.map D f y = 1 →
      ∃ a : f.ker, ∃ z ∈ B, C.i a.val * z = y := by
  obtain ⟨K,hK,h⟩ := C.cover
  let F := C.map D f
  let s : Δ → Γ := invFun f
  have hS := D.proper (hK.image F.continuous).inv
  refine ⟨_,(hS.image (fun d => C.i (s d))).isCompact.mul hK,?_⟩
  intro y hy
  obtain ⟨n,z,hz,rfl⟩ := h y
  rw [map_mul,C.map_apply] at hy
  have hn : f n ∈ D.i ⁻¹' (F '' K)⁻¹ := by
    exact ⟨z,hz,eq_inv_of_mul_eq_one_right hy⟩
  have he : f (s (f n)) = f n := invFun_eq ⟨n,rfl⟩
  have hk : n * (s (f n))⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨⟨_,hk⟩,_,Set.mem_mul.mpr ⟨_,⟨f n,hn,rfl⟩,z,hz,rfl⟩,?_⟩
  change C.i (n * (s (f n))⁻¹) * (C.i (s (f n)) * z) = _
  rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left]

/-- A homomorphism is injective on real completions exactly when its
discrete kernel is finite. -/
theorem map_injective_iff : Injective (C.map D f) ↔ Finite f.ker := by
  constructor
  · intro h
    have hk : f.ker ≤ C.i.ker := by
      intro g hg
      apply MonoidHom.mem_ker.mpr
      apply h
      rw [C.map_apply,MonoidHom.mem_ker.mp hg,map_one,map_one]
    have := C.finite
    exact Finite.of_injective (Subgroup.inclusion hk) (Subgroup.inclusion_injective hk)
  · intro hf
    obtain ⟨B,hB,h⟩ := C.ker_cover D f
    have hK := ((Set.finite_univ (α := f.ker)).image (fun a => C.i a.val)).isCompact.mul hB
    intro x y he
    apply C.chart.equal_of_compact_powers _ _ hK
    intro n
    obtain ⟨a,z,hz,ha⟩ := h ((x^n)⁻¹ * y^n)
      (by rw [map_mul,map_inv,map_pow,map_pow,he,inv_mul_cancel])
    exact Set.mem_mul.mpr ⟨_,⟨a,Set.mem_univ _,rfl⟩,_,hz,ha⟩

end OneSided.RealCompletion
