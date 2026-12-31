module

public import OneSided.AffineRealization
public import OneSided.SpectrumBridgeAutomatic
public import OneSided.ProductCoverShadow
public import OneSided.VectorModelMalcev

/-!
# Start with the translation lattice only

Restrict the source action to a normal subgroup of finite index.
This avoids assuming an affine realization of the whole deck group,
its torsion freeness or even its action on the completion. Matching
orbits in the reverse direction forces hyperbolicity.
-/

@[expose] public section
noncomputable section
open Function Metric Set
namespace OneSided

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    {N : Subgroup Γ} [N.Normal] [N.FiniteIndex]

namespace OrbitNet
theorem restrict (A : OrbitNet Γ X) (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] :
    Nonempty (OrbitNet N X) := by
  let rep := MalcevLattice.rep N
  obtain ⟨D,hD⟩ := (Set.finite_range (fun q : Γ ⧸ N => dist (rep q • A.o) A.o)).bddAbove
  obtain ⟨C,hC⟩ := A.dense
  refine ⟨A.o,fun R => (A.finite R).preimage N.subtype_injective.injOn,
    C+D,fun x => ?_⟩
  obtain ⟨g,hg⟩ := hC x
  let q := QuotientGroup.mk' N g
  obtain ⟨a,ha⟩ := MalcevLattice.cosets
    (show QuotientGroup.mk' N g = QuotientGroup.mk' N (rep q) from
      (MalcevLattice.rep_eq q).symm)
  refine ⟨a,(dist_triangle _ (g • A.o) _).trans (add_le_add hg ?_)⟩
  change dist (g • A.o) (a.val • A.o) ≤ D
  rw [ha,mul_smul,dist_smul]
  exact hD ⟨q,rfl⟩

variable {Y : Type*} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]
    {F : X ≃ₜ X} {U : Y ≃ₜ Y} {θ : Γ ≃* Γ}

theorem bound_in_target [ProperSpace Y] (A : OrbitNet Γ X) (B : OrbitNet Γ Y)
    (ht : ∀ g x, F (g • x) = θ g • F x) (hu : ∀ g y, U (g • y) = θ g • U y)
    (ex : BoundedExpansive F) (sh : GlobalShadow F) :
    ∃ C : ℝ, ∀ y z : Y, (∃ R : ℝ, ∀ n : ℤ, dist ((U^n) y) ((U^n) z) ≤ R) →
      dist y z ≤ C := by
  obtain ⟨W,hw,ha⟩ := B.matching A hu ht ex sh
  obtain ⟨C,hC⟩ := ha.backward 0
  refine ⟨C,?_⟩
  rintro y z ⟨R,hR⟩
  obtain ⟨K,hK⟩ := ha.forward R
  have he : W y = W z := by
    refine ex _ _ ⟨K,fun n => ?_⟩
    rw [← matched_iterates hw,← matched_iterates hw]
    exact hK _ _ (hR n)
  exact hC y z (by rw [he,dist_self])

end OrbitNet

namespace MalcevLattice

section
variable {G : Type*} [Group G] [MetricSpace G] [ProperSpace G] [IsIsometricSMul G G]
    (D : MalcevLattice N G)

omit [N.Normal] [N.FiniteIndex] in
theorem translations :
    letI := MulAction.compHom G D.i
    Nonempty (OrbitNet N G) := by
  let _ := MulAction.compHom G D.i
  refine ⟨(1 : G),fun R => ?_,?_⟩
  · apply (D.proper _ (isCompact_closedBall (1 : G) R)).subset
    intro g hg
    change dist (D.i g * 1) 1 ≤ R at hg
    rw [mul_one] at hg
    exact hg
  obtain ⟨K,hK,hk⟩ := D.compact
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 1).mp hK.isBounded
  refine ⟨R,fun y => ?_⟩
  obtain ⟨g,x,hx,rfl⟩ := hk y
  refine ⟨g,?_⟩
  change dist (D.i g * x) (D.i g * 1) ≤ R
  rw [dist_mul_left]
  exact hR hx

end

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group.IsNilpotent G] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : MalcevLattice N G) (J : LogCoordinates.GroupChart W G)

def NoCompactOrbit (L : G ≃ₜ* G) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ u : ℤ → G, (∀ n, u n ∈ K) →
    (∀ n, L (u n) = u (n+1)) → u 0 = 1

include J in
theorem match_translation [ProperSpace X] (A : OrbitNet Γ X) {F : X ≃ₜ X}
    (prod : BoundedProduct F) (sh : GlobalShadow F)
    (θ : N ≃* N) (ht : ∀ g : N, ∀ x : X, F (g • x) = θ g • F x) :
    NoCompactOrbit (D.extend θ) ∧ ∃ T : X ≃ₜ G, Semiconj T F (D.extend θ) ∧ ∀ g : N, ∀ x, T (g • x) = D.i g * T x := by
  let _ := J.metric
  have : ProperSpace G := J.proper_ambient
  have : IsIsometricSMul G G := J.left_invariant
  let _ := MulAction.compHom G D.i
  have : IsIsometricSMul N G := ⟨fun g => isometry_smul G (D.i g)⟩
  have : IsIsometricSMul N X := ⟨fun g => isometry_smul X g.val⟩
  obtain ⟨B⟩ := D.translations
  obtain ⟨Z⟩ := A.restrict N
  let L := D.extend θ
  have hl (g : N) (y : G) : L.toHomeomorph (g • y) = θ g • L.toHomeomorph y := by
    change D.extend θ (D.i g * y) = D.i (θ g) * D.extend θ y
    rw [map_mul,D.extends_on]
  have bound := Z.bound_in_target B ht hl prod.expansive sh
  have hu (y : G) : L.toHomeomorph y = 1 * L y := (one_mul _).symm
  have hyp := SpectrumBridge.automatic_affine (J.linearPart L) J.Exp
    (J.linearPart_exp L) 1 hu bound
  obtain ⟨s,e⟩ := SpectrumBridge.hyperbolic_dynamics (J.linearPart L) hyp
  have ex := J.affine_expansive (J.linearPart_exp L) hu e
  have st := J.affine_global_shadow (J.linearPart_exp L) hu s
  obtain ⟨T,hT,hg,-⟩ := Z.conjugacy B ht hl prod ex st
  refine ⟨?_,T,hT,hg⟩
  intro K hK u hm he
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall 1).mp hK.isBounded
  apply ex
  refine ⟨C,fun i => ?_⟩
  have h₁ (i : ℤ) : L.toHomeomorph ((fun _ : ℤ => (1:G)) i) = (fun _ => 1) (i+1) :=
    map_one L
  rw [complete_orbit (F := L.toHomeomorph) u he,complete_orbit _ h₁]
  exact hC (hm i)

end MalcevLattice
end OneSided
