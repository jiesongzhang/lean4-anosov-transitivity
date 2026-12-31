module

public import OneSided.VectorModelFixed
public import OneSided.VectorModelDeckLift

/-!
# Realizing a discrete automorphism by an affine normalizer

The linear extension of the restriction intertwines the two
representations by uniqueness on the lattice. A finite affine action
on the unknown right shift then gives the required normalizer.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevLattice
open Function LogCoordinates

variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {N : Subgroup Γ} [N.Normal] (D : MalcevLattice N G)
    (θ : Γ ≃* Γ) (hθ : ∀ g, θ g ∈ N ↔ g ∈ N)

def restrict (θ : Γ ≃* Γ) (hθ : ∀ g, θ g ∈ N ↔ g ∈ N) : N ≃* N where
  toFun n := ⟨θ n, (hθ _).mpr n.property⟩
  invFun n := ⟨θ.symm n, (hθ _).mp (by rw [θ.apply_symm_apply]; exact n.property)⟩
  left_inv n := Subtype.ext (θ.symm_apply_apply _)
  right_inv n := Subtype.ext (θ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul θ _ _)

def prolong (θ : Γ ≃* Γ) (hθ : ∀ g, θ g ∈ N ↔ g ∈ N) : G ≃ₜ* G :=
  D.extend (restrict θ hθ)

omit [N.Normal] in
theorem prolong_i (n : N) : D.prolong θ hθ (D.i n) = D.i (restrict θ hθ n) :=
  D.extends_on _ n

theorem prolong_α (g : Γ) (x : G) :
    D.prolong θ hθ (D.α g x) = D.α (θ g) (D.prolong θ hθ x) := by
  let L := D.prolong θ hθ
  have he : (D.α g).trans L = L.trans (D.α (θ g)) := by
    apply D.unique
    intro n
    change D.prolong θ hθ (D.α g (D.i n)) = D.α (θ g) (D.prolong θ hθ (D.i n))
    rw [D.α_i, D.prolong_i, D.prolong_i, D.α_i]
    apply congrArg D.i
    apply Subtype.ext
    change θ (g * n.val * g⁻¹) = θ g * θ n.val * (θ g)⁻¹
    rw [map_mul, map_mul, map_inv]
  exact DFunLike.congr_fun he x

variable [IsTopologicalGroup G] [N.FiniteIndex] [Group.IsNilpotent G]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (P : GroupChart W G) {a : Γ → G} (ha : D.Offsets a) (hc : D.Exact a)

include P ha hc in
theorem shift :
    ∃ d : G, ∀ g, D.prolong θ hθ (a g) * d = D.α (θ g) d * a (θ g) := by
  let F := D.prolong θ hθ
  let ρ (g : Γ) (x : G) := (F (a g))⁻¹ * D.α (θ g) x * a (θ g)
  let C (g : Γ) := D.linear a (θ g)
  have hm (g k : Γ) (x : G) : ρ (g*k) x = ρ g (ρ k x) := by
    unfold ρ F
    rw [map_mul θ, ← hc, ← hc (θ g), D.α_mul, map_mul (D.prolong _ _), D.prolong_α]
    simp only [map_mul, map_inv]
    group
  have hn (n : N) (x : G) : ρ n.val x = x := by
    change (D.prolong θ hθ (a n.val))⁻¹ * D.α (restrict θ hθ n).val x *
      a (restrict θ hθ n).val = x
    rw [D.at_sub ha hc, D.at_sub ha hc, D.prolong_i, D.α_sub]
    group
  have hr (g : Γ) (x y : G) : ρ g (x*y) = ρ g x * C g y := by
    unfold ρ C
    rw [map_mul, D.linear_apply]
    group
  obtain ⟨d,hd⟩ := affine_fixed P ρ C hm hn hr
  refine ⟨d, fun g => ?_⟩
  have h := hd g
  unfold ρ F at h
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

variable [LocallyCompactSpace G] [T2Space G] (ht : ∀ g : Γ, IsOfFinOrder g → g = 1)

include P hθ in
theorem normalizer :
    ∃ R : (D.deck ha hc ht).Normalizing, R.φ = θ ∧
      ∃ d : G, ∀ x, R.lift x = D.prolong θ hθ x * d := by
  obtain ⟨d,hd⟩ := D.shift θ hθ P ha hc
  let L := (D.prolong θ hθ).trans (inner d⁻¹)
  have he (x : G) : d * L x = D.prolong θ hθ x * d := by
    change d * (d⁻¹ * D.prolong θ hθ x * (d⁻¹)⁻¹) = _
    group
  refine ⟨⟨d, L, θ, ?_⟩, rfl, d, he⟩
  intro g x
  rw [he, he, D.deck_act, D.deck_act, map_mul, D.prolong_α, mul_assoc, hd, map_mul, mul_assoc]

/- A Malcev lattice inside the normal finite-index subgroup suffices for
both a cocompact affine deck group and its prescribed normalizer. -/
include P ht hθ in
theorem realize :
    ∃ (A : AffineDeck G Γ) (R : A.Normalizing), R.φ = θ ∧
      (∀ n : N, ∀ x, A.act n.val x = D.i n * x) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ y, ∃ g : Γ, ∃ x ∈ K, A.act g x = y) ∧
      (∃ d : G, ∀ x, R.lift x = D.prolong θ hθ x * d) := by
  obtain ⟨a,ha,hc⟩ := D.exact_offsets P
  obtain ⟨R,hφ,hd⟩ := D.normalizer θ hθ P ha hc ht
  exact ⟨D.deck ha hc ht, R, hφ, D.deck_sub ha hc ht, D.compact_reps ha hc ht, hd⟩

end OneSided.MalcevLattice
