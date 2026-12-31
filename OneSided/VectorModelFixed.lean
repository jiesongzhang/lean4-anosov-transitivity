module

public import OneSided.VectorModelCocycle

/-!
# Fixed points for affine actions factoring through a finite group

At each central height, move the current point by the exponential
average of the displacements. All the new displacements fall in the
preceding central layer.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevLattice
open Function LogCoordinates LogCoordinates.GroupChart

variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {N : Subgroup Γ} [N.Normal] [N.FiniteIndex]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (P : GroupChart W G)
    (ρ : Γ → G → G) (C : Γ → G ≃ₜ* G)
    (hm : ∀ g k x, ρ (g*k) x = ρ g (ρ k x))
    (hn : ∀ (m : N) x, ρ m.val x = x)
    (ha : ∀ g x y, ρ g (x*y) = ρ g x * C g y)

include P hm hn ha

theorem improve (n : ℕ) (x : G) (h : ∀ g, x⁻¹ * ρ g x ∈ centerStep G (n+1)) :
    ∃ y, ∀ g, y⁻¹ * ρ g y ∈ centerStep G n := by
  let e (g : Γ) := x⁻¹ * ρ g x
  let u := average P N e
  have en (m : N) (g : Γ) : e (m.val*g) = e g := by simp [e,hm,hn]
  have ee (g k : Γ) : e (g*k) = e g * C g (e k) := by
    have ht := ha g x (e k)
    rw [show x * e k = ρ k x by simp [e]] at ht
    change x⁻¹ * ρ (g*k) x = x⁻¹ * ρ g x * C g (e k)
    rw [hm, ht, mul_assoc]
  refine ⟨x*u, fun g => ?_⟩
  have he := congrArg (fun f => cp G n (average P N f)) (funext (ee g))
  change cp G n (average P N (fun k => e (g*k))) =
    cp G n (average P N (fun k => e g * C g (e k))) at he
  rw [average_shift P e en, average_mul P (fun _ => e g) (fun k => C g (e k))
    (fun _ => h g) (fun k => map_central _ (h k)), average_const, average_map] at he
  change cp G n u = cp G n (e g) * cp G n (C g u) at he
  apply (QuotientGroup.eq_one_iff _).mp
  change cp G n _ = 1
  rw [ha, mul_inv_rev, mul_assoc, ← mul_assoc x⁻¹, show x⁻¹ * ρ g x = e g by rfl,
    map_mul, map_mul, ← he, map_inv, inv_mul_cancel]

theorem affine_fixed [Group.IsNilpotent G] : ∃ x, ∀ g, ρ g x = x := by
  obtain ⟨k,hk⟩ := Group.IsNilpotent.nilpotent G
  suffices ∀ n, (∃ x, ∀ g, x⁻¹ * ρ g x ∈ centerStep G n) → ∃ x, ∀ g, ρ g x = x from
    this k ⟨1, by simp [centerStep, hk]⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨x,hx⟩
    exact ⟨x, fun g => (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hx g))).symm⟩
  | succ n ih =>
    rintro ⟨x,hx⟩
    exact ih (improve P ρ C hm hn ha n x hx)

end OneSided.MalcevLattice
