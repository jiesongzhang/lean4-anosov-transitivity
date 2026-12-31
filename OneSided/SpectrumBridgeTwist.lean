module

public import OneSided.VectorModelCanonical

/-!
# Inner twists on the nilpotent Lie algebra

The adjoint exponential acts trivially on each consecutive quotient of
the lower central series. Consequently an automorphism with no fixed
vectors still has no fixed vectors after an arbitrary inner twist.
-/

@[expose] public section

open Function Module LieModule
namespace OneSided.SpectrumBridge

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieModule.IsNilpotent L L]

theorem adjoint_difference (X Y : L) (k : ℕ) (h : Y ∈ lowerCentralSeries ℝ L L k) :
    adjointExp X Y - Y ∈ lowerCentralSeries ℝ L L (k+1) := by
  let := Module.restrictScalars ℚ ℝ L
  let A : End ℝ L := LieAlgebra.ad ℝ L X
  let S := lowerCentralSeries ℝ L L (k+1)
  obtain ⟨n,hn⟩ : _root_.IsNilpotent A := isNilpotent_toEnd_of_isNilpotent ℝ L L X
  have hn' : A^(n+1) = 0 := by rw [pow_succ,hn,zero_mul]
  have hm (i : ℕ) : (A ^ (i+1)) Y ∈ S := by
    induction i with
    | zero =>
      rw [pow_one]
      unfold S
      rw [lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top X) h
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact S.lie_mem (x := X) ih
  change _root_.IsNilpotent.exp A Y - Y ∈ S.toSubmodule
  rw [_root_.IsNilpotent.exp_eq_sum hn',Finset.sum_range_succ',LinearMap.add_apply,
    pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,one_apply_eq_self,
    add_sub_cancel_right,LinearMap.sum_apply]
  apply S.toSubmodule.sum_mem
  intro i _
  rw [LinearMap.smul_apply]
  exact S.toSubmodule.smul_of_tower_mem _ (hm i)

variable [FiniteDimensional ℝ L]

omit [LieModule.IsNilpotent L L] in
/-- Pull membership back through an injective endomorphism preserving
a subspace. Finite dimension makes the restriction surjective. -/
private theorem pull_mem (B : End ℝ L) (hB : Injective B)
    (S : Submodule ℝ L) (hS : ∀ y ∈ S, B y ∈ S)
    {x : L} (hx : B x ∈ S) : x ∈ S := by
  have hi : Injective (B.restrict hS) := by
    intro u v h
    exact Subtype.ext (hB (congrArg Subtype.val h))
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp hi ⟨B x,hx⟩
  have he : (u : L) = x := hB (congrArg Subtype.val hu)
  exact he ▸ u.property

theorem no_fixed_twist (A : L ≃ₗ⁅ℝ⁆ L) (hA : ∀ x, A x = x → x = 0)
    (X Y : L) (h : adjointExp X (A Y) = Y) : Y = 0 := by
  let B : End ℝ L := LinearMap.id - A.toLinearMap
  have hi : Injective B := by
    intro x y he
    have hxy : B (x-y) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (hA _ (sub_eq_zero.mp hxy).symm)
  have ha (k : ℕ) (x : L) (hx : x ∈ lowerCentralSeries ℝ L L k) :
      A x ∈ lowerCentralSeries ℝ L L k :=
    LieIdeal.map_lowerCentralSeries_le k (f := A.toLieHom) (LieIdeal.mem_map hx)
  have hm (k : ℕ) : Y ∈ lowerCentralSeries ℝ L L k := by
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact LieSubmodule.mem_top _
    | succ k ih =>
      let S := (lowerCentralSeries ℝ L L (k+1)).toSubmodule
      have hs (x : L) (hx : x ∈ S) : B x ∈ S := S.sub_mem hx (ha _ _ hx)
      apply pull_mem B hi S hs
      have hu := adjoint_difference X (A Y) k (ha k Y ih)
      rw [h] at hu
      exact hu
  obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  exact (LieSubmodule.mem_bot Y).mp (hk ▸ hm k)

end OneSided.SpectrumBridge
