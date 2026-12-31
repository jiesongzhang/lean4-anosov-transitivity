module

public import OneSided.MalcevRepExact
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of the real completion

Linearize the extension of a discrete homomorphism in exponential
coordinates. Rank-nullity now proves additivity of dimension for exact
sequences, also allowing finite kernel at the left end and finite index
at the right end.
-/

@[expose] public section
noncomputable section
namespace OneSided.RealCompletion
open Set Function Module

variable {Γ Δ Λ : Type*} [Group Γ] [Group Δ] [Group Λ]
    (C : RealCompletion Γ) (D : RealCompletion Δ) (E : RealCompletion Λ)
    (g : Λ →* Γ) (f : Γ →* Δ)

/-- A discrete homomorphism gives a real linear map. -/
def linear : RealCoords C.d →ₗ[ℝ] RealCoords D.d :=
  (C.extension_linear D.chart (D.i.comp f)).choose.toLinearMap

theorem map_exp (v : RealCoords C.d) :
    C.map D f (C.chart.Exp v) = D.chart.Exp (C.linear D f v) :=
  (C.extension_linear D.chart (D.i.comp f)).choose_spec v

theorem linear_log (x : C.G) :
    C.linear D f (C.chart.Exp.symm x) = D.chart.Exp.symm (C.map D f x) := by
  apply D.chart.Exp.injective
  rw [← C.map_exp,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

theorem linear_injective (hi : Injective (C.map D f)) : Injective (C.linear D f) := by
  intro v w h
  apply C.chart.Exp.injective
  apply hi
  rw [C.map_exp,C.map_exp,h]

theorem linear_surjective (hs : Surjective (C.map D f)) : Surjective (C.linear D f) := by
  intro v
  obtain ⟨x,hx⟩ := hs (D.chart.Exp v)
  exact ⟨C.chart.Exp.symm x, by rw [C.linear_log,hx,Homeomorph.symm_apply_apply]⟩

theorem linear_exact (he : g.range = f.ker) :
    LinearMap.range (E.linear C g) = LinearMap.ker (C.linear D f) := by
  ext v
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  have hi := D.chart.Exp.injective.eq_iff (a := C.linear D f v) (b := 0)
  rw [← hi,← C.map_exp,D.chart.zero,C.map_exact D E g f he]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨E.chart.Exp w,E.map_exp C g w⟩
  · rintro ⟨x,hx⟩
    exact ⟨E.chart.Exp.symm x,by rw [E.linear_log,hx,Homeomorph.symm_apply_apply]⟩

theorem dim_add (he : g.range = f.ker) (hg : Finite g.ker) (hf : f.range.FiniteIndex) :
    D.d + E.d = C.d := by
  have hi := E.linear_injective C g ((E.map_injective_iff C g).mpr hg)
  have hs := C.linear_surjective D f ((C.map_surjective_iff D f).mpr hf)
  have hn := (C.linear D f).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, ← C.linear_exact D E g f he,
    LinearMap.finrank_range_of_inj hi] at hn
  simpa only [RealCoords,finrank_pi,Fintype.card_fin] using hn

theorem dim_eq_of_bijective (h : Bijective (C.map D f)) : C.d = D.d := by
  let L := LinearEquiv.ofBijective (C.linear D f)
    ⟨C.linear_injective D f h.1,C.linear_surjective D f h.2⟩
  simpa only [RealCoords,finrank_pi,Fintype.card_fin] using L.finrank_eq

theorem dim_eq_of_isogeny (hf : Finite f.ker) (hi : f.range.FiniteIndex) : C.d = D.d :=
  C.dim_eq_of_bijective D f ((C.map_bijective_iff D f).mpr ⟨hf,hi⟩)

theorem dim_eq (e : Γ ≃* Δ) : C.d = D.d :=
  C.dim_eq_of_bijective D e.toMonoidHom (C.equiv D e).bijective

end OneSided.RealCompletion
