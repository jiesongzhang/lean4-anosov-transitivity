module

public import OneSided.CoarseOrbit

/-!
# An injective equivariant semiconjugacy on the covers

Shadow one selected pseudo-orbit for each point. Uniqueness enforces
dynamical and group equivariance, even for a discontinuous selection.
The bounded product property on the source prevents collapse.
-/

@[expose] public section
open Function Dynamics Metric
namespace OneSided
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X ≃ₜ X} {L : Y ≃ₜ Y} {H : X → Y}

theorem matched_iterates (h : Semiconj H F L) (n : ℤ) (x : X) :
    H ((F^n) x) = (L^n) (H x) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,homeomorph_zpow_natCast_eq_iterate,homeomorph_zpow_natCast_eq_iterate]
    exact h.iterate_right n x
  | negSucc n =>
    have hi : Semiconj H F.symm L.symm := by
      intro y
      apply L.injective
      rw [← h,F.apply_symm_apply,L.apply_symm_apply]
    change H ((F^(-((n+1 : ℕ) : ℤ))) x) = (L^(-((n+1 : ℕ) : ℤ))) (H x)
    rw [← homeomorph_symm_zpow_apply,← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate,homeomorph_zpow_natCast_eq_iterate]
    exact hi.iterate_right _ x

theorem BoundedProduct.expansive (h : BoundedProduct F) : BoundedExpansive F := by
  rintro x y ⟨C,hC⟩
  apply (h y y).unique _ ⟨⟨0,fun _ => (dist_self _).le⟩,⟨0,fun _ => (dist_self _).le⟩⟩
  constructor
  · exact ⟨C,fun n => by simpa only [homeomorph_zpow_natCast_eq_iterate] using hC n⟩
  · exact ⟨C,fun n => by simpa only [← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate] using hC (-(n : ℤ))⟩

/-- From any approximate semiconjugacy to a genuine one. -/
theorem GlobalShadow.correct (sh : GlobalShadow L) (ex : BoundedExpansive L) (w : X → Y)
    {R : ℝ} (hw : ∀ x, dist (L (w x)) (w (F x)) ≤ R) :
    ∃ H : X → Y, Semiconj H F L ∧ ∃ C : ℝ, ∀ x, dist (H x) (w x) ≤ C := by
  obtain ⟨C,hC⟩ := sh R
  have h (x : X) : ∃ y, ∀ n : ℤ, dist ((L^n) y) (w ((F^n) x)) ≤ C := by
    apply hC
    intro n
    rw [add_comm,homeomorph_zpow_add_apply,zpow_one]
    exact hw _
  choose T ht using h
  refine ⟨T,?_,C,fun x => by simpa using ht x 0⟩
  intro x
  apply ex
  refine ⟨C+C,fun n => ?_⟩
  have a := ht (F x) n
  have b := ht x (n+1)
  rw [homeomorph_zpow_add_apply,homeomorph_zpow_add_apply,zpow_one,zpow_one] at b
  exact (dist_triangle_right _ _ _).trans (add_le_add a b)

variable {Γ : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [IsIsometricSMul Γ X]
    [IsIsometricSMul Γ Y] {A : OrbitNet Γ X} {B : OrbitNet Γ Y} {θ : Γ ≃* Γ}

theorem OrbitNet.matching [ProperSpace X] (A : OrbitNet Γ X) (B : OrbitNet Γ Y)
    (hf : ∀ g x, F (g • x) = θ g • F x) (hl : ∀ g y, L (g • y) = θ g • L y)
    (ex : BoundedExpansive L) (sh : GlobalShadow L) :
    ∃ H : X → Y, Semiconj H F L ∧ Aligned A B H := by
  obtain ⟨R,hR⟩ := A.dense
  choose s hs using hR
  obtain ⟨K,hK⟩ := A.defect B hf hl s hs
  obtain ⟨T,ht,C,hC⟩ := sh.correct ex (fun x => s x • B.o) hK
  exact ⟨T,ht,max R C,fun x => ⟨s x,(hs _).trans (le_max_left _ _),
    (hC x).trans (le_max_right _ _)⟩⟩

theorem Aligned.injective (h : Aligned A B H) (hs : Semiconj H F L)
    (ex : BoundedExpansive F) : Injective H := by
  intro x y he
  obtain ⟨C,hC⟩ := h.backward 0
  apply ex
  refine ⟨C,fun n => hC _ _ ?_⟩
  rw [matched_iterates hs,matched_iterates hs,he,dist_self]

omit [IsIsometricSMul Γ X] in
theorem twisted_iterate (hf : ∀ g x, F (g • x) = θ g • F x) (n : ℤ) (g : Γ) (x : X) :
    (F^n) (g • x) = (θ^n) g • (F^n) x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm,homeomorph_zpow_add_apply,homeomorph_zpow_add_apply,
      zpow_add,zpow_one,zpow_one,ih,hf]
    rfl
  | pred n ih =>
    apply F.injective
    have e := (zpow_add F 1 (-↑n - 1)).symm
    have d := (zpow_add θ 1 (-↑n - 1)).symm
    rw [zpow_one,show 1 + (-↑n - 1 : ℤ) = -↑n by omega] at e d
    rw [hf,← Homeomorph.mul_apply,← Homeomorph.mul_apply,e,ih]
    exact congrArg (fun a : Γ ≃* Γ => a g • (F ^ (-(n : ℤ))) x) d.symm

theorem Aligned.equivariant (h : Aligned A B H) (hs : Semiconj H F L)
    (hf : ∀ g x, F (g • x) = θ g • F x) (hl : ∀ g y, L (g • y) = θ g • L y)
    (ex : BoundedExpansive L) (g : Γ) (x : X) : H (g • x) = g • H x := by
  obtain ⟨C,hC⟩ := h.equivariant_error
  apply ex
  refine ⟨C,fun n => ?_⟩
  rw [← matched_iterates hs,twisted_iterate hf,twisted_iterate hl,← matched_iterates hs]
  exact hC _ _

end OneSided
