module

public import OneSided.SpectrumBridgeTorusDimension
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.GroupTheory.Index

/-!
# Fundamental group of the classified manifold

The toral covering gives a normal free abelian subgroup of full rank.
The quotient is isomorphic to the very finite group in the model.
-/

@[expose] public section
open Function Set Topology
namespace OneSided

namespace SpectrumBridge
variable {n : ℕ}

theorem modOne_local : IsLocalHomeomorph (@modOne n) := by
  intro x
  choose e h he using fun i : Fin n => AddCircle.isLocalHomeomorph_coe (1 : ℝ) (x i)
  refine ⟨OpenPartialHomeomorph.pi e,fun i _ => h i,?_⟩
  exact funext fun v => funext fun i => congrFun (he i) (v i)

theorem fundamental_torus (y : StandardTorus n) :
    Nonempty (FundamentalGroup (StandardTorus n) y ≃* Multiplicative (Fin n → ℤ)) := by
  let i : (Fin n → ℤ) →+ RealCoords n :=
    AddMonoidHom.mk' (fun z j => z j) (fun a b => by ext; simp)
  let _ := AddAction.compHom (RealCoords n) i
  have he (x y : RealCoords n) : modOne x = modOne y ↔ x ∈ AddAction.orbit (Fin n → ℤ) y := by
    rw [modOne_eq]
    constructor
    · intro h
      choose z hz using h
      exact ⟨z,eq_sub_iff_add_eq.mp (show i z = x-y from funext hz)⟩
    · rintro ⟨z,rfl⟩
      change IntegerPoint (i z + y - y)
      rw [add_sub_cancel_right]
      exact fun j => ⟨z j,rfl⟩
  have hc : IsAddQuotientCoveringMap (@modOne n) (Fin n → ℤ) := by
    refine ⟨modOne_quotient,⟨fun z => continuous_const.add continuous_id⟩,fun {_ _} => he _ _,?_⟩
    intro x
    obtain ⟨φ,hφ,hm⟩ := modOne_local x
    refine ⟨φ.source,φ.open_source.mem_nhds hφ,?_⟩
    rintro z ⟨_,⟨a,ha,rfl⟩,hb⟩
    have hm' := (he (z +ᵥ a) a).mpr ⟨z,rfl⟩
    rw [hm] at hm'
    have hz : i z + a = a := φ.injOn hb ha hm'
    have hi : i z = 0 := add_right_cancel (hz.trans (zero_add _).symm)
    exact funext fun j => Int.cast_injective
      ((congrFun hi j).trans (Int.cast_zero (R := ℝ)).symm)
  obtain ⟨v,hv⟩ := hc.surjective y
  exact ⟨(hc.fundamentalGroupEquiv (x := y) ⟨v,hv⟩).trans (MulEquiv.inv' _).symm⟩

theorem injective_pi_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) {x : X} {y : Y} (h : p x = y) :
    Injective (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ (show p x = y from h)) := by
  subst y
  intro a b hab
  apply CategoryTheory.End.ext_iff.mpr
  apply hp.injective_path_homotopic_map x x
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply,
    CategoryTheory.End.ext_iff] at hab
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using hab

end SpectrumBridge



open SpectrumBridge

theorem TorusClassification.fundamental {M : Type*} [TopologicalSpace M]
    {f : M → M} {n : ℕ} {Δ : Type*} [Group Δ] {r : ℝ}
    (C : TorusClassification f n Δ r) (x : M) :
    ∃ (B : Subgroup (FundamentalGroup M x)) (_ : B.Normal),
      B.FiniteIndex ∧ IsMulCommutative B ∧
      Nonempty (B ≃* Multiplicative (Fin n → ℤ)) ∧
      Nonempty ((FundamentalGroup M x ⧸ B) ≃* Δ) := by
  have : Finite Δ := C.finite
  have : Finite Δᵐᵒᵖ := Finite.of_equiv Δ (MulEquiv.inv' Δ).toEquiv
  let _ := Orbit.action C.action
  have : ContinuousConstSMul Δ (StandardTorus n) := ⟨fun g => (C.action g).continuous⟩
  have : ProperlyDiscontinuousSMul Δ (StandardTorus n) := ⟨fun _ _ => Set.toFinite _⟩
  have : IsCancelSMul Δ (StandardTorus n) := isCancelSMul_iff_eq_one_of_smul_eq.mpr C.free
  have h : IsQuotientCoveringMap (Orbit.mk C.action) Δ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let p := C.conj.symm ∘ Orbit.mk C.action
  have hp : IsQuotientCoveringMap p Δ := h.homeomorph_comp C.conj.symm
  obtain ⟨y,hy⟩ := hp.surjective x
  let e : p ⁻¹' {x} := ⟨y,hy⟩
  let m := hp.fundamentalGroupToMulOpposite e
  have hB : Nonempty (m.ker ≃* Multiplicative (Fin n → ℤ)) := by
    unfold m
    rw [hp.ker_fundamentalGroupToMulOpposite,hp.ker_monodromyPerm e]
    obtain ⟨i⟩ := fundamental_torus y
    exact ⟨(MonoidHom.ofInjective (injective_pi_map hp.isCoveringMap hy)).symm.trans i⟩
  obtain ⟨i⟩ := hB
  refine ⟨m.ker,inferInstance,Subgroup.finiteIndex_ker m,?_,⟨i⟩,?_⟩
  · exact IsMulCommutative.of_comm fun a b => i.injective (by rw [map_mul,map_mul,mul_comm])
  · exact ⟨(QuotientGroup.quotientKerEquivOfSurjective m
      (hp.fundamentalGroupToMulOpposite_surjective e)).trans (MulEquiv.inv' _).symm⟩

end OneSided
