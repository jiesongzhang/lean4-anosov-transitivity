module

public import OneSided.JordanSpectrum

/-!
# The dynamical stable and unstable subspaces

For the lifted block map, the two coordinate planes are characterized
by convergence to zero under forward and backward iteration. In
particular the previous distortion calculation concerns exactly the
stable subspace defined by the dynamics.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Filter Topology

private theorem contracted_iff (F : Space ≃L[ℝ] Space)
    (S U : Submodule ℝ Space) (h : IsCompl S U)
    {K q : ℝ} (h₀ : 0 < q) (h₁ : q < 1)
    (hb : ∀ n : ℕ, (∀ z ∈ S, ‖(F^n) z‖ ≤ K*q^n * ‖z‖) ∧
      (∀ z ∈ U, ‖z‖ ≤ K*q^n * ‖(F^n) z‖)) (z : Space) :
    z ∈ S ↔ Tendsto (fun n : ℕ => (F^n) z) atTop (𝓝 0) := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).const_mul K
  rw [mul_zero] at hl
  have hs (v : Space) (hv : v ∈ S) : Tendsto (fun n : ℕ => (F^n) v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := hl.mul_const ‖v‖
    rw [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => (hb n).1 v hv)
  refine ⟨hs z,fun hz => ?_⟩
  have hmem : z ∈ S ⊔ U := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hmem
  have hw' : Tendsto (fun n : ℕ => (F^n) w) atTop (𝓝 0) := by
    simpa only [map_add,add_sub_cancel_left,sub_zero] using hz.sub (hs v hv)
  have ht := hl.mul (tendsto_zero_iff_norm_tendsto_zero.mp hw')
  rw [mul_zero] at ht
  have hle : ‖w‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall (fun n => (hb n).2 w hw))
  rwa [norm_le_zero_iff.mp hle,add_zero]

namespace Spectrum

variable {A : SL} (D : Spectrum A)

theorem stable_iff (z : Space) :
    z ∈ axis D.v ↔ Tendsto (fun n : ℕ => (lift (linear A) ^ n) z) atTop (𝓝 0) := by
  obtain ⟨_,_,_,hq,hq',hb⟩ := D.bounds
  exact contracted_iff _ _ _ D.split hq hq' hb z

theorem unstable_iff (z : Space) :
    z ∈ axis D.w ↔ Tendsto (fun n : ℕ => ((lift (linear A)).symm ^ n) z) atTop (𝓝 0) := by
  obtain ⟨K,q,_,hq,hq',hb⟩ := D.bounds
  refine contracted_iff _ _ _ D.split.symm (K := K) hq hq' ?_ z
  intro n
  let F := lift (linear A)
  have backwards (x : Space) : (F ^ n) ((F.symm ^ n) x) = x := by
    change (F ^ n) ((F⁻¹ ^ n) x) = x
    rw [inv_pow]
    exact (F ^ n).apply_symm_apply x
  have preimage {v : Plane} {r : ℝ} (hr : 0 < r) (he : linear A v = r • v)
      (x : Space) (hx : x ∈ axis v) : (F.symm ^ n) x ∈ axis v := by
    have hx' := hx
    rw [← maps_axis (linear A) hr he n] at hx'
    obtain ⟨y,hy,hy'⟩ := Submodule.mem_map.mp hx'
    have : y = (F.symm ^ n) x := (F ^ n).injective (hy'.trans (backwards x).symm)
    exact this ▸ hy
  constructor
  · intro x hx
    have h := (hb n).2 _ (preimage (inv_pos.mpr D.pos) D.unstable _ hx)
    rw [backwards] at h
    exact h
  · intro x hx
    have h := (hb n).1 _ (preimage D.pos D.stable _ hx)
    rw [backwards] at h
    exact h

end Spectrum
end OneSided.Jordan
