module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Hyperbolic derivative blocks from invariant coordinate axes

Injectivity of the ambient derivative restricts to each invariant axis.
Finite dimensionality then supplies the two linear equivalences. The
lower expansion estimate on the second axis bounds its inverse directly.
-/

@[expose] public section

open scoped NNReal

namespace OneSided

theorem invariant_blocks {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : E × V →L[ℝ] E × V) (hL : Function.Injective L) (a : ℝ≥0)
    (hs : ∀ u : E, (L (u,0)).2 = 0 ∧ ‖(L (u,0)).1‖ ≤ a * ‖u‖)
    (hu : ∀ v : V, (L (0,v)).1 = 0 ∧ ‖v‖ ≤ a * ‖(L (0,v)).2‖) :
    ∃ (P : E ≃L[ℝ] E) (Q : V ≃L[ℝ] V),
      L = P.toContinuousLinearMap.prodMap Q.toContinuousLinearMap ∧
      ‖P.toContinuousLinearMap‖ ≤ (a : ℝ) ∧ ‖Q.symm.toContinuousLinearMap‖ ≤ (a : ℝ) := by
  let S := (LinearMap.fst ℝ E V).comp (L.toLinearMap.comp (LinearMap.inl ℝ E V))
  let U := (LinearMap.snd ℝ E V).comp (L.toLinearMap.comp (LinearMap.inr ℝ E V))
  have hS : Function.Injective S := by
    intro x y h
    have he : L (x,0) = L (y,0) :=
      Prod.ext h ((hs x).1.trans (hs y).1.symm)
    exact congrArg Prod.fst (hL he)
  have hU : Function.Injective U := by
    intro x y h
    have he : L (0,x) = L (0,y) :=
      Prod.ext ((hu x).1.trans (hu y).1.symm) h
    exact congrArg Prod.snd (hL he)
  let P := (LinearEquiv.ofInjectiveEndo S hS).toContinuousLinearEquiv
  let Q := (LinearEquiv.ofInjectiveEndo U hU).toContinuousLinearEquiv
  refine ⟨P,Q,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change L (u,v) = ((L (u,0)).1,(L (0,v)).2)
    calc
      L (u,v) = L (u,0) + L (0,v) := by rw [← map_add]; simp
      _ = _ := Prod.ext (by simp [(hu v).1]) (by simp [(hs u).1])
  · exact P.toContinuousLinearMap.opNorm_le_bound a.coe_nonneg fun u => (hs u).2
  · apply Q.symm.toContinuousLinearMap.opNorm_le_bound a.coe_nonneg
    intro v
    have h : ‖Q.symm v‖ ≤ (a : ℝ) * ‖Q (Q.symm v)‖ := (hu (Q.symm v)).2
    rwa [Q.apply_symm_apply] at h

end OneSided
