module

public import OneSided.LiftSpectrum
public import OneSided.InverseTorus

/-!
# Inversion on standard tori and reciprocal roots

Both assertions refer to the inverse of the same integral matrix. The
characteristic polynomial is considered over ℂ after extension of scalars.
-/

@[expose] public section
open Matrix Module
namespace OneSided.TorusLine

variable {n : ℕ} (B : (Matrix (Fin n) (Fin n) ℤ)ˣ)

theorem mul_inverse_vec {K : Type} [CommRing K] (v : Fin n → K) :
    B.val.map (Int.castRingHom K) *ᵥ B.inv.map (Int.castRingHom K) *ᵥ v = v := by
  rw [mulVec_mulVec,← Matrix.map_mul,B.val_inv,Matrix.map_one _ (map_zero _) (map_one _),
    one_mulVec]

theorem inverse_toral {T : StandardTorus n ≃ₜ StandardTorus n}
    (hT : ∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) (x : RealCoords n) :
    T.symm (modOne x) = modOne (B.inv.map (Int.castRingHom ℝ) *ᵥ x) := by
  apply T.injective
  rw [T.apply_symm_apply,hT,mul_inverse_vec B]

theorem inverse_root {z : ℂ} (hz : (B.inv.charpoly.map (Int.castRingHom ℂ)).IsRoot z) :
    z ≠ 0 ∧ (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z⁻¹ := by
  rw [← Matrix.charpoly_map,← Matrix.charpoly_toLin',← End.hasEigenvalue_iff_isRoot_charpoly] at hz ⊢
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : B.inv.map (Int.castRingHom ℂ) *ᵥ v = z • v := hv.apply_eq_smul
  have h := mul_inverse_vec B v
  rw [he,Matrix.mulVec_smul] at h
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_smul] at h
    exact hv.2 h.symm
  refine ⟨hn,End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨End.mem_eigenspace_iff.mpr ?_,hv.2⟩⟩
  rw [Matrix.toLin'_apply,eq_inv_smul_iff₀ hn]
  exact h

end OneSided.TorusLine
