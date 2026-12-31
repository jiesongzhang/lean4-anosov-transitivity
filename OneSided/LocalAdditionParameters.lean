module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Regularity in the spatial variable

A continuously varying family is represented near one parameter by
a Euclidean C² map evaluated on continuous data. Differentiating in
the spatial variable preserves joint continuity, and gives a uniform
Lipschitz estimate in that variable on a neighborhood.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {P D Z B : Type} [TopologicalSpace P]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

structure Parametric (f : P → Z → B) (d : P → D) (F : D × Z → B) (p : P) : Prop where
  continuous : ContinuousAt d p
  smooth : ContDiffAt ℝ 2 F (d p,0)
  agree : ∀ᶠ t : P × Z in 𝓝 (p,0), f t.1 t.2 = F (d t.1,t.2)

namespace Parametric
variable {f : P → Z → B} {d : P → D} {F : D × Z → B} {p : P}

/-- A continuous change of parameter is allowed, including restriction
to pieces of the compact parameter space. -/
theorem pullback {T : Type} [TopologicalSpace T] {π : T → P} {q : T} {g : T → Z → B}
    (h : Parametric f d F (π q)) (hc : ContinuousAt π q)
    (he : ∀ᶠ t : T × Z in 𝓝 (q,0), g t.1 t.2 = f (π t.1) t.2) :
    Parametric g (d ∘ π) F q := by
  refine ⟨h.continuous.comp hc,h.smooth,?_⟩
  filter_upwards [he,(hc.tendsto.prodMap_nhds (tendsto_id (α := Z))).eventually h.agree]
    with t ht hu
  exact ht.trans hu

def spatial (F : D × Z → B) (u : D × Z) : Z →L[ℝ] B :=
  (fderiv ℝ F u).comp (ContinuousLinearMap.inr ℝ D Z)

theorem regular (h : Parametric f d F p) :
    ContDiffAt ℝ 1 (spatial F) (d p,0) :=
  (h.smooth.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const

theorem tendsto_data (h : Parametric f d F p) :
    Tendsto (fun t : P × Z => (d t.1,t.2)) (𝓝 (p,0)) (𝓝 (d p,0)) :=
  h.continuous.prodMap_nhds tendsto_id

theorem formula (h : Parametric f d F p) :
    ∀ᶠ t : P × Z in 𝓝 (p,0), fderiv ℝ (f t.1) t.2 = spatial F (d t.1,t.2) := by
  filter_upwards [h.tendsto_data.eventually (h.smooth.eventually (by norm_num)),
    eventually_eventually_nhds.mpr h.agree] with t ht he
  have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp t.2
    (hasFDerivAt_prodMk_right (d t.1) t.2)
  have hv : f t.1 =ᶠ[𝓝 t.2] F ∘ Prod.mk (d t.1) :=
    ((continuous_const (y := t.1)).prodMk continuous_id).continuousAt.eventually he
  exact (hd.congr_of_eventuallyEq hv).fderiv

theorem joint (h : Parametric f d F p) :
    ContinuousAt (fun t : P × Z => fderiv ℝ (f t.1) t.2) (p,0) :=
  (h.regular.continuousAt.comp (f := fun t : P × Z => (d t.1,t.2))
    (x := (p,0)) h.tendsto_data).congr (h.formula.mono (fun _ he => he.symm))

theorem lipschitz (h : Parametric f d F p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : P × Z in 𝓝 (p,0),
      ‖fderiv ℝ (f t.1) t.2 - fderiv ℝ (f t.1) 0‖ ≤ K * ‖t.2‖ := by
  obtain ⟨K,s,hs,hK⟩ := h.regular.exists_lipschitzOnWith
  have h₁ := h.tendsto_data.eventually (eventually_mem_set.mpr hs)
  have h₂ : Tendsto (fun t : P × Z => (t.1,(0 : Z))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  refine ⟨K,by positivity,?_⟩
  filter_upwards [h.formula,h₂.eventually h.formula,h₁,h₂.eventually h₁] with t he he' h₃ h₄
  have hb := hK.dist_le_mul (d t.1,t.2) h₃ (d t.1,0) h₄
  rw [he,show fderiv ℝ (f t.1) 0 = _ from he']
  simpa [Prod.dist_eq,dist_eq_norm, norm_nonneg] using hb

end Parametric
end OneSided.LocalAddition
