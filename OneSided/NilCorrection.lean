module

public import OneSided.LinearCorrection

/-!
# Bounded corrections for nilpotent automorphisms

At each step we solve a difference equation on the entire vector space.
The central addition formula lowers the remaining error by one term of
the upper central series. The linear solution need not take values in a
chosen complement, or even in a prescribed invariant subspace.
-/

@[expose] public section
open Function Set Metric Subgroup
open scoped Pointwise
namespace OneSided.LogCoordinates.GroupChart
variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (P : GroupChart W G) {A : W ≃L[ℝ] W} {L : G ≃ₜ* G}
    (hl : Semiconj P.Exp A L) (sh : GlobalShadow A.toHomeomorph)

include P hl sh

theorem central_correction (n : ℕ) {K : Set G} (hk : IsCompact K) :
    ∃ B : Set G, IsCompact B ∧ ∀ e : ℤ → G, (∀ i, e i ∈ K) →
      (∀ i, e i ∈ upperCentralSeries G n) → ∃ b : ℤ → G, (∀ i, b i ∈ B) ∧
      ∀ i : ℤ, b (i+1) = e i * L (b i) := by
  induction n generalizing K with
  | zero =>
    refine ⟨{1},isCompact_singleton,fun e _ he => ⟨fun _ => 1,fun _ => rfl,fun i => ?_⟩⟩
    have h : e i = 1 := he i
    rw [h,map_one,one_mul]
  | succ n ih =>
    obtain ⟨S,hS,lin⟩ := linear_correction A sh (hk.image P.Exp.symm.continuous)
    let T := P.Exp '' S
    have ht : IsCompact T := hS.image P.Exp.continuous
    obtain ⟨B,hB,corr⟩ := ih (ht.inv.mul (hk.mul (ht.image L.toHomeomorph.continuous)))
    refine ⟨T * B,ht.mul hB,fun e he hcen => ?_⟩
    obtain ⟨v,hv,hstep⟩ := lin (fun i => P.Exp.symm (e i))
      (fun i => mem_image_of_mem _ (he i))
    let u := fun i => P.Exp (v i)
    have hu (i) : u i ∈ T := mem_image_of_mem _ (hv i)
    let r := fun i : ℤ => (u (i+1))⁻¹ * (e i * L (u i))
    have hr (i) : r i ∈ T⁻¹ * (K * L.toHomeomorph '' T) :=
      Set.mul_mem_mul (Set.inv_mem_inv.mpr (hu _))
        (Set.mul_mem_mul (he i) (mem_image_of_mem L.toHomeomorph (hu i)))
    have hc (i) : r i ∈ upperCentralSeries G n := by
      have h := P.correction_mod_center (n := n) (P.Exp.symm (e i)) (A (v i))
        (by rw [P.Exp.apply_symm_apply]; exact hcen i)
      rw [← hstep i,P.Exp.apply_symm_apply,hl _] at h
      exact h
    obtain ⟨b,hb,hb'⟩ := corr r hr hc
    refine ⟨fun i => u i * b i,fun i => Set.mul_mem_mul (hu i) (hb i),fun i => ?_⟩
    dsimp only
    rw [hb',map_mul]
    unfold r
    rw [← mul_assoc,mul_inv_cancel_left,mul_assoc]

theorem nil_correction [Group.IsNilpotent G] {K : Set G} (hk : IsCompact K) :
    ∃ B : Set G, IsCompact B ∧ ∀ e : ℤ → G, (∀ i, e i ∈ K) →
      ∃ b : ℤ → G, (∀ i, b i ∈ B) ∧ ∀ i : ℤ, b (i+1) = e i * L (b i) := by
  obtain ⟨n,hn⟩ := Group.IsNilpotent.nilpotent G
  obtain ⟨B,hB,h⟩ := P.central_correction hl sh n hk
  exact ⟨B,hB,fun e he => h e he (fun i => by rw [hn]; exact mem_top _)⟩

end OneSided.LogCoordinates.GroupChart
