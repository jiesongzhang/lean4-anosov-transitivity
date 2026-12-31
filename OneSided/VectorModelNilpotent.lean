module

public import OneSided.VectorModelJacobi
public import Mathlib.GroupTheory.Nilpotent

/-!
# From nilpotent group multiplication to nilpotent Lie brackets

A curve through the identity contained in term k of the group upper
central series has velocity in term k of the Lie algebra upper central
series. The argument differentiates group commutators and uses closedness
only for linear subspaces. No subgroup smoothness theorem is needed.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Filter Topology commutatorElement

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

theorem product_velocity {u v : ℝ → W} {x y : W} (hu : HasDerivAt u x 0)
    (hv : HasDerivAt v y 0) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
    HasDerivAt (fun t => law P.Exp (u t,v t)) (x+y) 0 := by
  have hm := (P.smooth.differentiable one_ne_zero (0,0)).hasFDerivAt
  have e : fderiv ℝ (law P.Exp) (0,0) (x,y) = x+y :=
    (hm.comp_hasDerivAt_of_eq 0 ((deriv_line x).prodMk (deriv_line y)) (by simp)).unique
      (product_deriv (law P.Exp) hm.differentiableAt P.id_right P.id_left x y)
  rw [← e]
  exact hm.comp_hasDerivAt_of_eq 0 (hu.prodMk hv) (by simp [hu0,hv0])

theorem commutator_velocity (g : G) {u : ℝ → W} {y : W} (hu : HasDerivAt u y 0)
    (hu0 : u 0 = 0) :
    HasDerivAt (fun t => P.Exp.symm ⁅g, P.Exp (u t)⁆) (P.conjugate g y - y) 0 := by
  have h := P.product_velocity ((P.conjugate g).hasFDerivAt.comp_hasDerivAt 0 hu)
    hu.neg (by simp [hu0]) (by simp [hu0])
  simpa only [Function.comp_apply, law, P.exp_conjugate, Pi.neg_apply, P.neg,
    commutatorElement_def, sub_eq_add_neg] using h

variable [FiniteDimensional ℝ W]

/-- Velocities respect the group and Lie upper central series at every stage. -/
theorem central_velocity (k : ℕ) {u : ℝ → W} {y : W} (hu : HasDerivAt u y 0)
    (hu0 : u 0 = 0) (hc : ∀ t, P.Exp (u t) ∈ Subgroup.upperCentralSeries G k) :
    letI := P.lieRing
    letI := P.lieAlgebra
    y ∈ (⊥ : LieSubmodule ℝ W W).ucs k := by
  let _ := P.lieRing
  let _ := P.lieAlgebra
  induction k generalizing u y with
  | zero =>
    have hz (t : ℝ) : u t = 0 := by
      apply P.Exp.injective
      rw [P.zero]
      exact Subgroup.mem_bot.mp (hc t)
    have hy : y = 0 := hu.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq
      (Eventually.of_forall hz))
    rw [hy]
    exact zero_mem _
  | succ k ih =>
    let N := (⊥ : LieSubmodule ℝ W W).ucs k
    have he (g : G) : P.conjugate g y - y ∈ N := by
      apply ih (P.commutator_velocity g hu hu0) (by simp [hu0, P.zero])
      intro t
      rw [Homeomorph.apply_symm_apply, ← commutatorElement_inv]
      exact (Subgroup.upperCentralSeries G k).inv_mem
        (Subgroup.mem_upperCentralSeries_succ_iff.mp (hc t) g)
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
    intro x
    have hclosed := N.toSubmodule.isClosed_of_finiteDimensional
    change P.bracket x y ∈ N.toSubmodule
    apply hclosed.mem_of_tendsto (P.bracket_deriv x y).tendsto_slope_zero_right
    apply Eventually.of_forall
    intro t
    rw [zero_smul, P.zero, P.conjugate_one]
    exact N.toSubmodule.smul_mem _ (he _)

/-- Group nilpotence suffices for the nilpotent Lie algebra input. -/
theorem lie_nilpotent [Group.IsNilpotent G] :
    letI := P.lieRing
    letI := P.lieAlgebra
    LieModule.IsNilpotent W W := by
  let _ := P.lieRing
  let _ := P.lieAlgebra
  obtain ⟨k, hk⟩ := Group.IsNilpotent.nilpotent G
  refine (LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ).mpr ⟨k, top_unique ?_⟩
  intro y _
  exact P.central_velocity k (deriv_line y) (zero_smul _ _) (by simp [hk])

end OneSided.LogCoordinates.GroupChart
