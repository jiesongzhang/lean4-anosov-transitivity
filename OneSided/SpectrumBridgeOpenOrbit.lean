module

public import OneSided.SpectrumBridgeTwist
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Tactic.Group

/-!
# Twisted conjugacy orbits are open

In coordinates centered at b the orbit map is a product with linear
terms I and −Ad(b)A. The strict derivative is onto by the lower central
series argument. The inverse function theorem therefore gives an open
neighborhood of b in its twisted conjugacy orbit.
-/

@[expose] public section

open Function Filter Topology Set Module
namespace OneSided

namespace LogCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem product_range (m : W × W → W) (hm : ContDiff ℝ 1 m)
    (hl : ∀ x, m (x,0) = x) (hr : ∀ x, m (0,x) = x)
    (A : W →L[ℝ] W) (hA : ∀ x, A x = x → x = 0) :
    range (fun x => m (x,-A x)) ∈ 𝓝 0 := by
  let u (x : W) := m (x,-A x)
  have hu : ContDiff ℝ 1 u := hm.comp (contDiff_id.prodMk A.contDiff.neg)
  have hd := hu.hasStrictFDerivAt (x := 0) one_ne_zero
  have he (x : W) : fderiv ℝ u 0 x = x + -A x := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (deriv_line x) (by simp)
    have hp := product_deriv m (hm.differentiable one_ne_zero _) hl hr x (-A x)
    exact h.unique (by simpa only [Function.comp_def,u,map_smul,smul_neg] using hp)
  have h₀ (x : W) (hx : fderiv ℝ u 0 x = 0) : x = 0 := by
    rw [he,← sub_eq_add_neg] at hx
    exact hA _ (sub_eq_zero.mp hx).symm
  have hi : Injective (fderiv ℝ u 0) := by
    intro x y hxy
    exact sub_eq_zero.mp (h₀ _ (by rw [map_sub,hxy,sub_self]))
  have h := hd.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hu₀ : u 0 = 0 := by simp only [u,map_zero,neg_zero,hl]
  rw [hu₀] at h
  rw [← h]
  exact range_mem_map

end LogCoordinates

namespace ExponentialChart

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
    (D : ExponentialChart G L) (F : G ≃ₜ* G)
    (hF : ∀ X, D.linear F X = X → X = 0)

include hF in
theorem orbit_nhds (b : G) : range (fun x : G => x * b * (F x)⁻¹) ∈ 𝓝 b := by
  let W := Fin (finrank ℝ L) → ℝ
  let e : L ≃L[ℝ] W := (Module.finBasis ℝ L).equivFunL
  let m := logProduct D.log e
  let A : W →L[ℝ] W := e.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (adjointExp (D.log b))).comp
      ((D.linear F).toContinuousLinearMap.comp e.symm.toContinuousLinearMap))
  have hA (x) : e.symm (A x) = adjointExp (D.log b) (D.linear F (e.symm x)) :=
    e.symm_apply_apply _
  have h₀ (x) (hx : A x = x) : x = 0 := by
    have h := hA x
    rw [hx] at h
    have hz : e.symm x = 0 :=
      SpectrumBridge.no_fixed_twist (D.lie F) hF _ _ h.symm
    exact e.symm.injective (hz.trans (map_zero _).symm)
  have hp := LogCoordinates.product_range m D.smooth
    (by intro; simp [m,logProduct]) (by intro; simp [m,logProduct]) A h₀
  let p (g : G) := e (D.log (g*b⁻¹))
  have hc : Continuous p := e.continuous.comp
    (D.log.continuous.comp (continuous_id.mul continuous_const))
  have hpb : p b = 0 := by simp [p]
  have ht := hc.tendsto b
  rw [hpb] at ht
  filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝 (0 : W), z ∈ range (fun x => m (x,-A x)) from hp)]
    with g hg
  obtain ⟨z,hz⟩ := hg
  let y := D.log.symm (e.symm z)
  have he : D.log.symm (e.symm (A z)) = b * F y * b⁻¹ := by
    apply D.log.injective
    rw [D.log.apply_symm_apply,hA,D.adjoint_identity]
    exact congrArg _ (D.linear_apply F _)
  change e (D.log (y * D.log.symm (e.symm (-A z)))) = e (D.log (g * b⁻¹)) at hz
  have hu := D.log.injective (e.injective hz)
  rw [map_neg,D.exp_neg,he] at hu
  refine ⟨y,?_⟩
  apply (mul_left_injective b⁻¹)
  change y * b * (F y)⁻¹ * b⁻¹ = g * b⁻¹
  rw [← hu]
  group

include hF in
/-- An affine transformation with no nonzero fixed vector in its
linear part has a unique fixed point. All twisted conjugacy orbits
are open, so connectedness forces them to be a single orbit. -/
theorem affine_fixed (a : G) : ∃! x, a * F x = x := by
  let e := D.log.trans (Module.finBasis ℝ L).equivFunL.toHomeomorph
  have : ConnectedSpace G := e.connectedSpace_iff.mpr inferInstance
  let S := range (fun x : G => x * (F x)⁻¹)
  have hop : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl⟩
    apply mem_of_superset (D.orbit_nhds F hF _)
    rintro _ ⟨y,rfl⟩
    exact ⟨y*x,by simp only [map_mul,mul_inv_rev,mul_assoc]⟩
  have hcl : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    apply mem_of_superset (D.orbit_nhds F hF b)
    rintro _ ⟨y,rfl⟩
    rintro ⟨z,hz⟩
    apply hb
    refine ⟨y⁻¹*z,?_⟩
    change z * (F z)⁻¹ = y * b * (F y)⁻¹ at hz
    change y⁻¹*z * (F (y⁻¹*z))⁻¹ = b
    calc
      _ = y⁻¹ * (z * (F z)⁻¹) * F y := by rw [map_mul,map_inv]; group
      _ = b := by rw [hz]; group
  have he := (show IsClopen S from ⟨hcl,hop⟩).eq_univ (range_nonempty _)
  obtain ⟨x,hx⟩ := show a ∈ S by rw [he]; exact mem_univ _
  have hx' : a * F x = x := by rw [← hx]; exact inv_mul_cancel_right _ _
  refine ⟨x,hx',fun y hy => ?_⟩
  have hu : F (x⁻¹*y) = x⁻¹*y := by
    rw [map_mul,map_inv]
    calc
      _ = (a * F x)⁻¹ * (a * F y) := by group
      _ = x⁻¹ * y := by rw [hx',hy]
  have hz := hF (D.log (x⁻¹*y)) (by rw [D.linear_log,hu])
  exact (inv_mul_eq_one.mp (D.log.injective (hz.trans D.log_one.symm))).symm

end ExponentialChart
end OneSided
