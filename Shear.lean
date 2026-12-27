import OneSided.Subexponential

/-!
# An unbounded example of equation (1.1)

The unit shear on the plane with the maximum norm has distortion
exactly (1 + n)² at time n. The base can be any nonempty compact metric
space with a continuous self-map.
-/

noncomputable section

namespace Shear

open OneSided

def shear (t : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (t • ContinuousLinearMap.id ℝ ℝ)

theorem apply_shear (t : ℝ) (x : ℝ × ℝ) : shear t x = (x.1, x.2 + t * x.1) := rfl

theorem inverse (t : ℝ) : (shear t).symm = shear (-t) := by
  apply ContinuousLinearEquiv.ext
  funext x
  change (x.1, x.2 - t * x.1) = _
  rw [apply_shear, neg_mul, sub_eq_add_neg]

theorem shear_norm (t : ℝ) : ‖(shear t).toContinuousLinearMap‖ = 1 + |t| := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
    have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
    change ‖(x.1, x.2 + t * x.1)‖ ≤ _
    rw [Prod.norm_mk, add_mul, one_mul]
    refine max_le (h₁.trans (le_add_of_nonneg_right (by positivity))) ?_
    apply (norm_add_le _ _).trans
    rw [norm_mul, Real.norm_eq_abs t]
    exact add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (abs_nonneg t))
  · obtain ⟨a,ha,hta⟩ : ∃ a : ℝ, |a| = 1 ∧ t * a = |t| := by
      rcases le_total 0 t with h | h
      · exact ⟨1,abs_one,by rw [mul_one, abs_of_nonneg h]⟩
      · exact ⟨-1,by simp,by rw [mul_neg_one, abs_of_nonpos h]⟩
    have hn := (shear t).toContinuousLinearMap.le_opNorm (a,1)
    change ‖(a, 1 + t * a)‖ ≤ _ at hn
    simp only [Prod.norm_mk, Real.norm_eq_abs, ha, hta, abs_one, max_self, mul_one,
      abs_of_nonneg (show 0 ≤ 1 + |t| by positivity)] at hn
    exact (le_max_right _ _).trans hn

variable {M : Type} [MetricSpace M] {g : M → M}

omit [MetricSpace M] in
theorem product (n : ℕ) (x : M) : segment g (fun _ => shear 1) n x = shear n := by
  induction n with
  | zero =>
    apply ContinuousLinearEquiv.ext
    funext z
    simp [OneSided.segment, apply_shear]
  | succ n ih =>
    rw [OneSided.segment, ih]
    apply ContinuousLinearEquiv.ext
    funext z
    simp [apply_shear, add_mul, add_assoc]

def exampleCocycle (hg : Continuous g) : Cocycle g (ℝ × ℝ) where
  step _ := shear 1
  continuous := hg
  regular n := by simp only [product]; exact continuous_const

variable (hg : Continuous g)

theorem exact_distortion (n : ℕ) (x : M) :
    distortion (segment g (exampleCocycle hg).step n x) = (1 + (n : ℝ)) ^ 2 := by
  simp only [exampleCocycle, product, distortion, inverse, shear_norm, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)), sq]

variable [Nonempty M] [CompactSpace M]

theorem equation11 : (exampleCocycle hg).Equation11 := by
  apply (exampleCocycle hg).equation11_of_polynomial 2 zero_le_one
  intro n x
  rw [exact_distortion, one_mul]

theorem unbounded : ¬ BddAbove (Set.range (exampleCocycle hg).Ks) := by
  rintro ⟨A,hA⟩
  obtain ⟨n,hn⟩ := exists_nat_gt A
  obtain ⟨x,hx⟩ := (exampleCocycle hg).Ks_attained n
  have hu := hA (Set.mem_range_self n)
  rw [hx, exact_distortion] at hu
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Shear

#print axioms Shear.equation11
#print axioms Shear.unbounded
