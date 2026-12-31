module

public import OneSided.BundleHolderAxes
public import OneSided.BundleHolderLocal

/-!
# Local extension into the group of invertible maps
-/

@[expose] public section
noncomputable section
open Function Filter Topology
namespace OneSided.BundleHolder

variable {M X E V W : Type*} [MetricSpace M]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S U : Submodule ℝ X} {p : M}

theorem LocalHolder.lift_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] {F : M → E →L[ℝ] W}
    (h : LocalHolder F p) (hp : Bijective (F p)) :
    ∃ Q : M → (E ≃L[ℝ] W), LocalHolder (fun y => (Q y : E →L[ℝ] W)) p ∧
      ∀ᶠ y in 𝓝 p, (Q y : E →L[ℝ] W) = F y := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let e : E ≃L[ℝ] W := (LinearEquiv.ofBijective (F p).toLinearMap hp).toContinuousLinearEquiv
  have hi : (F p).IsInvertible := ⟨e,rfl⟩
  let Q (y : M) := if h : (F y).IsInvertible then h.choose else e
  have he : ∀ᶠ y in 𝓝 p, (Q y : E →L[ℝ] W) = F y := by
    filter_upwards [h.continuousAt.eventually hi.eventually_nhds] with y hy
    rw [show Q y = hy.choose from dite_eq_left hy]
    exact hy.choose_spec
  exact ⟨Q,h.congr (EventuallyEq.symm he),he⟩

theorem bijective_center [FiniteDimensional ℝ X]
    (h : IsCompl S U) (s : E ≃ₗᵢ[ℝ] S) (u : V ≃ₗᵢ[ℝ] U)
    (Q : (E × V) →L[ℝ] W) (w : W →L[ℝ] X) (hw : Injective w)
    (he : ∀ z, w (Q z) = (s z.1).val + (u z.2).val) :
    Bijective Q := by
  have h₁ : Surjective (w.comp Q) := by
    intro x
    obtain ⟨a,ha⟩ := s.surjective ⟨proj h x,proj_mem h x⟩
    obtain ⟨b,hb⟩ := u.surjective ⟨proj h.symm x,proj_mem h.symm x⟩
    refine ⟨(a,b),?_⟩
    rw [ContinuousLinearMap.comp_apply,he]
    simp only [ha,hb]
    exact proj_add h _
  have h₂ (v : E) : w (Q (v,0)) = (s v).val := by simp [he]
  have h₃ (v : V) : w (Q (0,v)) = (u v).val := by simp [he]
  have hQ : FrameAt S U (w.comp Q) := by
    apply frame_of_axes h h₁
    · intro v
      rw [ContinuousLinearMap.comp_apply,h₂]
      exact ⟨(s v).property,s.norm_map v⟩
    · intro v
      rw [ContinuousLinearMap.comp_apply,h₃]
      exact ⟨(u v).property,u.norm_map v⟩
  refine ⟨fun _ _ e => hQ.injective (congrArg w e),?_⟩
  intro v
  obtain ⟨z,hz⟩ := h₁ (w v)
  exact ⟨z,hw hz⟩

end OneSided.BundleHolder

