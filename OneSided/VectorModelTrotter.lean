module

public import OneSided.VectorModelCharacter

/-!
# A dyadic product formula in C¹ group coordinates

Differentiating the two axes at the origin determines the derivative of
the multiplication map. A continuous map preserving products and squares
therefore preserves addition by taking a dyadic limit. Differentiability
of the map itself is not assumed.
-/

@[expose] public section
namespace OneSided.LogCoordinates
open Filter Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The first order term of a product of two small line elements. -/
theorem product_deriv (m : W × W → W) (hm : DifferentiableAt ℝ m (0, 0))
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x) (x y : W) :
    HasDerivAt (fun t : ℝ => m (t • x, t • y)) (x + y) 0 := by
  let A := fderiv ℝ m (0, 0)
  have hx : A (x, 0) = x := by
    have h := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((deriv_line x).prodMk (hasDerivAt_const 0 0)) (by simp)
    exact h.unique ((deriv_line x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hl (t • x)))
  have hy : A (0, y) = y := by
    have h := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 0).prodMk (deriv_line y)) (by simp)
    exact h.unique ((deriv_line y).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hr (t • y)))
  have ha : A (x, y) = x + y := by
    rw [show (x, y) = (x, (0 : W)) + (0, y) by simp, map_add, hx, hy]
  rw [← ha]
  exact hm.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((deriv_line x).prodMk (deriv_line y)) (by simp)

/-- Logarithmic form of the Lie–Trotter product limit along powers of two. -/
theorem dyadic_product (m : W × W → W) (hm : DifferentiableAt ℝ m (0, 0))
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x) (x y : W) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n • m (((2 : ℝ)⁻¹) ^ n • x, ((2 : ℝ)⁻¹) ^ n • y))
      atTop (𝓝 (x + y)) := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => pow_pos (by norm_num) n⟩
  have hp := (product_deriv m hm hl hr x y).tendsto_slope_zero_right.comp ht
  simpa only [Function.comp_def, zero_add, zero_smul, hl, sub_zero,
    inv_pow, inv_inv] using hp

/-- A square-preserving map is homogeneous under all dyadic dilations
and contractions, even without any regularity. -/
theorem dyadic_smul {u : W → W} (hu : ∀ x, u (x + x) = u x + u x) (x : W) (n : ℕ) :
    u ((2 : ℝ) ^ n • x) = (2 : ℝ) ^ n • u x ∧
    u (((2 : ℝ)⁻¹) ^ n • x) = ((2 : ℝ)⁻¹) ^ n • u x := by
  have h (z : W) (j : ℕ) : u ((2 : ℝ) ^ j • z) = (2 : ℝ) ^ j • u z := by
    induction j with
    | zero => rw [pow_zero, one_smul, one_smul]
    | succ j ih => rw [pow_succ', mul_smul, mul_smul, two_smul, two_smul, hu, ih]
  refine ⟨h x n, ?_⟩
  have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [inv_pow, eq_inv_smul_iff₀ hn, ← h, smul_inv_smul₀ hn]

/-- Continuous endomorphisms in exponential coordinates are additive.
Only continuity and preservation of the group law are used here. -/
theorem additive_of_product_hom (m : W × W → W) (hm : DifferentiableAt ℝ m (0, 0))
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x) (hdiag : ∀ x, m (x, x) = x + x)
    (u : W → W) (hu : Continuous u) (h : ∀ x y, u (m (x, y)) = m (u x, u y))
    (x y : W) : u (x + y) = u x + u y := by
  have hd (z : W) : u (z + z) = u z + u z := by rw [← hdiag, h, hdiag]
  have h1 := (hu.tendsto _).comp (dyadic_product m hm hl hr x y)
  have h2 := dyadic_product m hm hl hr (u x) (u y)
  apply tendsto_nhds_unique (h1.congr' _) h2
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, (dyadic_smul hd _ n).1, h, (dyadic_smul hd x n).2,
      (dyadic_smul hd y n).2]

end OneSided.LogCoordinates
