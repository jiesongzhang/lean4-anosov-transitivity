module

public import OneSided.BundleHolderProjection

/-!
# One-step estimate for the transported stable space

We measure the component of a transported stable vector in the
complementary space. Comparing transport before and after one iterate
costs the transport error. The remaining term contracts twice.
-/

@[expose] public section
noncomputable section
namespace OneSided.BundleHolder

variable {X Y R T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {S : Submodule ℝ X} {S' U' : Submodule ℝ Y}
    {S₁ : Submodule ℝ R} {S₂ U₂ : Submodule ℝ T}

/-- The norm of the off-diagonal block of a transport. -/
def cross (S : Submodule ℝ X) (h : IsCompl S' U') (J : X →L[ℝ] Y) : ℝ :=
  ‖(proj h.symm).comp (J.comp S.subtypeL)‖

theorem cross_nonneg (S : Submodule ℝ X) (h : IsCompl S' U') (J : X →L[ℝ] Y) :
    0 ≤ cross S h J :=
  norm_nonneg ((proj h.symm).comp (J.comp S.subtypeL))

theorem cross_apply (h : IsCompl S' U') (J : X →L[ℝ] Y) {v : X} (hv : v ∈ S) :
    ‖proj h.symm (J v)‖ ≤ cross S h J * ‖v‖ :=
  ((proj h.symm).comp (J.comp S.subtypeL)).le_opNorm ⟨v,hv⟩

theorem cross_le (h : IsCompl S' U') (J : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ v ∈ S, ‖proj h.symm (J v)‖ ≤ C * ‖v‖) :
    cross S h J ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v => hc v v.property

theorem cross_bound (S : Submodule ℝ X) (h : IsCompl S' U') (J : X →L[ℝ] Y)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hp : ∀ v, ‖proj h.symm v‖ ≤ A * ‖v‖) (hj : ‖J‖ ≤ K) :
    cross S h J ≤ A * K := by
  apply cross_le h J (by positivity)
  intro v _
  rw [mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left ((J.le_opNorm v).trans (by gcongr)) hA)

theorem cross_step (h : IsCompl S' U') (h' : IsCompl S₂ U₂)
    (J : X →L[ℝ] Y) (J' : R →L[ℝ] T) (D : X →L[ℝ] R) (D' : Y →L[ℝ] T)
    {A K q d : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hp : ∀ v, ‖proj h'.symm v‖ ≤ A * ‖v‖)
    (hs : ∀ v ∈ S, D v ∈ S₁ ∧ ‖D v‖ ≤ q * ‖v‖)
    (hs' : ∀ v ∈ S', D' v ∈ S₂)
    (hu' : ∀ v ∈ U', D' v ∈ U₂ ∧ ‖v‖ ≤ q * ‖D' v‖)
    (hj : ∀ v, ‖D' (J v) - J' (D v)‖ ≤ K*d*‖v‖) :
    cross S h J ≤ q*A*K*d + q*q*cross S₁ h' J' := by
  have hn := cross_nonneg S₁ h' J'
  apply cross_le h J (by positivity)
  intro v hv
  have hp' : ‖proj h'.symm (D' (J v)) - proj h'.symm (J' (D v))‖ ≤ A * (K*d*‖v‖) := by
    rw [← map_sub]
    exact (hp _).trans (mul_le_mul_of_nonneg_left (hj v) hA)
  have hc : ‖proj h'.symm (J' (D v))‖ ≤ cross S₁ h' J' * (q*‖v‖) :=
    (cross_apply h' J' (hs _ hv).1).trans (mul_le_mul_of_nonneg_left (hs _ hv).2 hn)
  calc
    _ ≤ q * ‖D' (proj h.symm (J v))‖ := (hu' _ (proj_mem _ _)).2
    _ = q * ‖proj h'.symm (D' (J v))‖ := by
      rw [proj_natural h.symm h'.symm D' (fun w hw => (hu' w hw).1) hs']
    _ ≤ q * (A * (K*d*‖v‖) + cross S₁ h' J' * (q*‖v‖)) :=
      mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add hp' hc)) hq
    _ = _ := by ring

end OneSided.BundleHolder

