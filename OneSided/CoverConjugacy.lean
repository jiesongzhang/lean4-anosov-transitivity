module

public import OneSided.OrbitSplice

/-!
# Equivariant conjugacy from the action on deck transformations

No map between the two covering spaces or their quotients is supplied.
The source has bounded product and the target has a global shadowing
bound. Properness gives the compactness needed for the limiting argument.
-/

@[expose] public section
open Function Filter Set Dynamics Metric Topology
namespace OneSided

variable {Γ X Y : Type*} [Group Γ] [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] [MulAction Γ X] [MulAction Γ Y]
    [IsIsometricSMul Γ X] [IsIsometricSMul Γ Y] {A : OrbitNet Γ X} {B : OrbitNet Γ Y}
    {F : X ≃ₜ X} {L : Y ≃ₜ Y} {H : X → Y} {θ : Γ ≃* Γ}

theorem Aligned.surjective (h : Aligned A B H) (hs : Semiconj H F L)
    (prod : BoundedProduct F) (ex : BoundedExpansive L) (sh : GlobalShadow L) :
    Surjective H := by
  intro y
  have hc := bounded_continuous hs ex (h.forward 1)
  have hcl := closed_coarse_range hc h.backward
  obtain ⟨C,hC⟩ := h.windows hs prod ex sh
  choose z hm hz using hC y
  have hb (n : ℕ) : z n ∈ range H ∩ closedBall y C :=
    ⟨hm n,mem_closedBall.mpr (by simpa using hz n 0 (by omega) (by omega))⟩
  obtain ⟨v,hv,s,hs',ht⟩ := ((isCompact_closedBall y C).inter_left hcl).tendsto_subseq hb
  have he : v = y := by
    apply ex
    refine ⟨C,fun k => ?_⟩
    apply le_of_tendsto ((((L^k).continuous.tendsto v).comp ht).dist
      (tendsto_const_nhds (x := (L^k) y)))
    filter_upwards [hs'.tendsto_atTop.eventually (eventually_ge_atTop k.natAbs)] with i hi
    exact hz (s i) k (by omega) (by omega)
  exact he ▸ hv.1

/-- A coarse conjugacy of actions has been upgraded to an exact,
equivariant homeomorphism for the original maps. -/
theorem OrbitNet.conjugacy (A : OrbitNet Γ X) (B : OrbitNet Γ Y)
    (hf : ∀ g x, F (g • x) = θ g • F x) (hl : ∀ g y, L (g • y) = θ g • L y)
    (prod : BoundedProduct F) (ex : BoundedExpansive L) (sh : GlobalShadow L) :
    ∃ T : X ≃ₜ Y, Semiconj T F L ∧ (∀ g : Γ, ∀ x, T (g • x) = g • T x) ∧
      Aligned A B T := by
  obtain ⟨H,hs,h⟩ := A.matching B hf hl ex sh
  let T := Equiv.ofBijective H ⟨h.injective hs prod.expansive,h.surjective hs prod ex sh⟩
  have inv : Semiconj T.symm L F := by
    intro y
    apply T.injective
    rw [T.apply_symm_apply]
    have h' : Semiconj T F L := hs
    rw [h' _,T.apply_symm_apply]
  have hc : Continuous T.symm := by
    apply bounded_continuous inv prod.expansive
    obtain ⟨C,hC⟩ := h.backward 1
    refine ⟨C,fun y z hyz => hC _ _ ?_⟩
    change dist (T (T.symm y)) (T (T.symm z)) ≤ 1
    rwa [T.apply_symm_apply,T.apply_symm_apply]
  exact ⟨⟨T,bounded_continuous hs ex (h.forward 1),hc⟩,hs,h.equivariant hs hf hl ex,h⟩

end OneSided
