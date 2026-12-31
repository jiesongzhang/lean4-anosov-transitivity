module

public import OneSided.VectorModelOrbit
public import OneSided.VectorModelHaar

/-!
# Restricting exponential coordinates to a subgroup

If the subgroup logarithms form a vector subspace, its product is C¹
by restriction and projection. Conjugation restricts to a unipotent
operator on that subspace. The additive volume therefore supplies a
Haar measure on the subgroup.
-/

@[expose] public section
noncomputable section

namespace OneSided.ExponentialChart
open Function Module MeasureTheory LogCoordinates

variable {G L S : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] [Group S] [TopologicalSpace S] (E : ExponentialChart G L)
    (i : S →* G)

/-- A parametrization of a subgroup by a linear space of logarithms. -/
structure Slice (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  Exp : W ≃ₜ S
  j : W →ₗ[ℝ] L
  inj : Injective i
  log_exp : ∀ w, E.log (i (Exp w)) = j w

namespace Slice
variable {E i} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : E.Slice i W)

theorem injective : Injective P.j := by
  intro x y h
  rw [← P.log_exp, ← P.log_exp] at h
  exact P.Exp.injective (P.inj (E.log.injective h))

theorem exp_j (x : W) : E.log.symm (P.j x) = i (P.Exp x) := by
  rw [← P.log_exp, Homeomorph.symm_apply_apply]

@[simp] theorem exp_zero : P.Exp 0 = 1 := by
  apply P.inj
  rw [← P.exp_j, map_zero, E.exp_zero, map_one]

theorem exp_double (x : W) : P.Exp (x+x) = P.Exp x * P.Exp x := by
  apply P.inj
  rw [← P.exp_j, map_add, E.exp_double, P.exp_j, map_mul]

theorem powers (k : ℕ) (x : W) : P.Exp ((k : ℝ) • x) = (P.Exp x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply P.inj
    rw [pow_succ, ← ih, map_mul, ← P.exp_j, map_smul, Nat.cast_succ, E.line,
      one_smul, P.exp_j, ← map_smul, P.exp_j]

variable [FiniteDimensional ℝ W]

theorem smooth : ContDiff ℝ 1 (law P.Exp) := by
  let e := (finBasis ℝ L).equivFunL
  let J := e.toLinearEquiv.toLinearMap.comp P.j
  let r := J.leftInverse.toContinuousLinearMap
  have hi : Injective J := e.injective.comp P.injective
  have hr (x : W) : r (e (P.j x)) = x := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hi) x
  have h : ContDiff ℝ 1 (fun z : W × W => (e (P.j z.1), e (P.j z.2))) :=
    (J.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      (J.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have he : law P.Exp = r ∘ logProduct E.log e ∘
      (fun z : W × W => (e (P.j z.1), e (P.j z.2))) := by
    funext ⟨x, y⟩
    simp only [Function.comp_apply, logProduct, ContinuousLinearEquiv.symm_apply_apply,
      P.exp_j, ← map_mul i]
    rw [← hr (law P.Exp (x, y)), ← P.log_exp, exp_law]
  rw [he]
  exact r.contDiff.comp (E.smooth.comp h)

omit [FiniteDimensional ℝ W] in
/-- Every conjugation in the subgroup intertwines with the ambient adjoint.
Nilpotence of the difference from the identity descends along the injection. -/
theorem unipotent [LieModule.IsNilpotent L L] (g : S) :
    ∃ C : End ℝ W, IsNilpotent (C - 1) ∧ ∀ y, P.Exp (C y) = g * P.Exp y * g⁻¹ := by
  let A := adjointExp (E.log (i g))
  let C : End ℝ W := P.j.leftInverse.comp (A.comp P.j)
  let f (x : W) := P.Exp.symm (g * P.Exp x * g⁻¹)
  have he (x : W) : P.j (f x) = A (P.j x) := by
    rw [← P.log_exp, ← P.log_exp, show P.Exp (f x) = _ from P.Exp.apply_symm_apply _,
      map_mul i, map_mul i, map_inv i, E.adjoint_identity]
  have hc (x : W) : C x = f x := by
    change P.j.leftInverse (A (P.j x)) = _
    rw [← he, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.injective)]
  refine ⟨C, ?_, fun x => by rw [hc]; exact P.Exp.apply_symm_apply _⟩
  have hn : IsNilpotent (A - 1) := by
    let := Module.restrictScalars ℚ ℝ L
    exact IsNilpotent.isNilpotent_exp_sub_one
      (LieModule.isNilpotent_toEnd_of_isNilpotent ℝ L L (E.log (i g)))
  obtain ⟨k, hk⟩ := hn
  have h (n : ℕ) (x : W) : P.j (((C - 1)^n) x) = ((A - 1)^n) (P.j x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub, hc, he, ih]
  refine ⟨k, ?_⟩
  ext x
  apply P.injective
  rw [h, hk, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem haar [LieModule.IsNilpotent L L] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace S] [BorelSpace S] [ContinuousMul S]
    (vol : Measure W) [vol.IsAddHaarMeasure] : (vol.map P.Exp).IsHaarMeasure :=
  LogCoordinates.haar P.Exp P.exp_zero P.exp_double P.smooth P.unipotent vol

end Slice
end OneSided.ExponentialChart
