module

public import OneSided.BundleHolderProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Normalized axes and complementary subspaces

An adapted surjection identifies each model axis isometrically with
the corresponding subspace. This works even for a zero-dimensional axis.
-/

@[expose] public section
noncomputable section
open Function
namespace OneSided.BundleHolder

variable {X E V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S U : Submodule ℝ X} {Q : (E × V) →L[ℝ] X}

structure FrameAt (S U : Submodule ℝ X) (Q : (E × V) →L[ℝ] X) : Prop where
  onto : Surjective Q
  stable : ∀ z, Q z ∈ S ↔ z.2 = 0
  unstable : ∀ z, Q z ∈ U ↔ z.1 = 0
  normS : ∀ u, ‖Q (u,0)‖ = ‖u‖
  normU : ∀ v, ‖Q (0,v)‖ = ‖v‖

theorem FrameAt.injective (h : FrameAt S U Q) : Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  exact Prod.ext ((h.unstable z).mp (hz.symm ▸ U.zero_mem)) ((h.stable z).mp (hz.symm ▸ S.zero_mem))

def FrameAt.left (h : FrameAt S U Q) : E ≃ₗᵢ[ℝ] S := by
  let i := Q.comp (ContinuousLinearMap.inl ℝ E V)
  let L : E →ₗᵢ[ℝ] S :=
    { toLinearMap := i.toLinearMap.codRestrict S (fun u => (h.stable (u,0)).mpr rfl)
      norm_map' := h.normS }
  refine LinearIsometryEquiv.ofSurjective L ?_
  intro w
  obtain ⟨⟨u,v⟩,he⟩ := h.onto w.val
  have hv : v = 0 := (h.stable _).mp (he.symm ▸ w.property)
  subst v
  exact ⟨u,Subtype.ext he⟩

def FrameAt.right (h : FrameAt S U Q) : V ≃ₗᵢ[ℝ] U := by
  let i := Q.comp (ContinuousLinearMap.inr ℝ E V)
  let L : V →ₗᵢ[ℝ] U :=
    { toLinearMap := i.toLinearMap.codRestrict U (fun v => (h.unstable (0,v)).mpr rfl)
      norm_map' := h.normU }
  refine LinearIsometryEquiv.ofSurjective L ?_
  intro w
  obtain ⟨⟨u,v⟩,he⟩ := h.onto w.val
  have hu : u = 0 := (h.unstable _).mp (he.symm ▸ w.property)
  subst u
  exact ⟨v,Subtype.ext he⟩

theorem FrameAt.residual (h : FrameAt S U Q) (z : E × V) :
    Q z - (h.left z.1).val ∈ U := by
  change Q z - Q (z.1,0) ∈ U
  rw [← map_sub,h.unstable]
  simp

theorem frame_of_axes [FiniteDimensional ℝ X] (h : IsCompl S U) (hQ : Surjective Q)
    (hs : ∀ u, Q (u,0) ∈ S ∧ ‖Q (u,0)‖ = ‖u‖)
    (hu : ∀ v, Q (0,v) ∈ U ∧ ‖Q (0,v)‖ = ‖v‖) :
    FrameAt S U Q := by
  have he (z : E × V) : Q z = Q (z.1,0) + Q (0,z.2) := by rw [← map_add]; simp
  refine ⟨hQ,?_,?_,fun u => (hs u).2,fun v => (hu v).2⟩
  · rintro ⟨u,v⟩
    constructor
    · intro hv
      have h₀ := proj_zero h.symm hv
      rw [he,map_add,proj_zero h.symm (hs _).1,proj_self h.symm (hu _).1,zero_add] at h₀
      exact norm_eq_zero.mp (by rw [← (hu _).2,h₀,norm_zero])
    · intro hv
      change v = 0 at hv
      subst v
      exact (hs u).1
  · rintro ⟨u,v⟩
    constructor
    · intro hu'
      have h₀ := proj_zero h hu'
      rw [he,map_add,proj_zero h (hu _).1,proj_self h (hs _).1,add_zero] at h₀
      exact norm_eq_zero.mp (by rw [← (hs _).2,h₀,norm_zero])
    · intro hu'
      change u = 0 at hu'
      subst u
      exact (hu v).1

end OneSided.BundleHolder

