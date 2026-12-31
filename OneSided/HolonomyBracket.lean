module

public import OneSided.HolonomyStrict
public import OneSided.HolonomySecants
public import OneSided.ChordArea

/-!
# Strict transverse derivative of the intrinsic bracket

Continuity in the two intrinsic leaves puts both chords in the
required cores. The bounded unstable legs of the rectangle stay
short near the chosen point. This supplies the strict derivative
used for the scalar area bound.
-/

@[expose] public section
open Filter Function Metric Set Topology
namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E} {H : C.StepCharts}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} {δ : ℝ}

theorem uniformTail (H : C.StepCharts) (hf : LocallyLipschitz f) (h11 : C.Equation11)
    (U : PathAtlas (power f N).symm) :
    ∃ δ : ℝ, 0 < δ ∧ H.UniformTail N U δ := by
  obtain ⟨δ,q,hδ,hq,hq',h⟩ := H.uniform_holonomy hf h11 U zero_lt_one
  refine ⟨δ,hδ,q,hq,hq',fun x y hxy => ?_⟩
  obtain ⟨T,hT,hi,_,_,ht⟩ := h x y hxy
  exact ⟨T,hT,fun n => by simpa only [one_mul] using hi n,ht.trans (by norm_num)⟩

namespace Chords

variable (V : H.Chords A)

theorem strict_on_leaf (D : LeafDifferential A C)
    (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x)
    (hr : V.Recenter)
    (h11 : C.Equation11) (hc : H.DiagonalControl) (ht : H.UniformTail N U δ) (hδ : 0 < δ)
    {x y : M} {F : OrbitLeaf A x → OrbitLeaf A y} {z : OrbitLeaf A x}
    (hF : ContinuousAt F z)
    (hleg : ∀ᶠ p in 𝓝 z, Reach (power f N).symm U.θ δ p.pt (F p).pt)
    {T : E ≃L[ℝ] E} (hT : Tendsto (fun n =>
      (H.approx N z.pt (F z).pt n).toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      ‖D.coord (F z).pt (F p.1).pt - D.coord (F z).pt (F p.2).pt -
        T (D.coord z.pt p.1.pt - D.coord z.pt p.2.pt)‖ ≤
        ε * ‖D.coord z.pt p.1.pt - D.coord z.pt p.2.pt‖ := by
  let l := 𝓝 (z,z)
  have hp : Tendsto Prod.fst l (𝓝 z) := continuous_fst.tendsto _
  have hq : Tendsto Prod.snd l (𝓝 z) := continuous_snd.tendsto _
  have ha := hF.tendsto.comp hp
  have hb := hF.tendsto.comp hq
  have h₁ := hp.dist hq
  have h₂ := ha.dist hb
  rw [dist_self] at h₁ h₂
  have core {a : M} {u v : OrbitLeaf A a} (h : dist u v < V.ρ) :
      u.pt ∈ orbitCore (power f N) V.ρ v.pt := fun n =>
    ((u.reach_dist v).estimate n).trans ((mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ A.nonneg A.lt.le)).trans h.le)
  have hs := V.strict hr h11 hc ht hδ hleg.self_of_nhds hT
    ((OrbitLeaf.continuous_pt.tendsto _).comp hq)
    ((OrbitLeaf.continuous_pt.tendsto _).comp hp)
    ((OrbitLeaf.continuous_pt.tendsto _).comp hb)
    ((OrbitLeaf.continuous_pt.tendsto _).comp ha)
    (by
      filter_upwards [h₁.eventually_lt_const V.pos,h₂.eventually_lt_const V.pos,
        hp.eventually hleg,hq.eventually hleg] with p hh hi h₃ h₄
      exact ⟨core hh,core hi,h₄,h₃,fun e => congrArg (OrbitLeaf.pt ∘ F) (OrbitLeaf.ext e)⟩)
    he
  simpa only [comp_apply,hv,sub_sub_sub_cancel_right] using hs

theorem strictHolonomy (D : LeafDifferential A C)
    (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x)
    (hr : V.Recenter) (B : LocalRectangle A U)
    (hf : LocallyLipschitz f) (h11 : C.Equation11) (hc : H.DiagonalControl) :
    B.StrictHolonomy D H := by
  obtain ⟨δ,hδ,ht⟩ := H.uniformTail hf h11 U
  obtain ⟨r,hR,hshort⟩ := B.eventually_short hδ
  refine ⟨r,hR,fun x y z hz hu T hT ε he => ?_⟩
  rw [← B.lift_pt hz.le] at hT
  have hd := V.strict_on_leaf D hv hr h11 hc ht hδ (B.lift_continuousAt hz)
    (hshort x y z hz hu) hT ε he
  have hn : ∀ᶠ p : OrbitLeaf A x in 𝓝 z, dist y p.pt ≤ B.ε :=
    ((continuous_const.dist OrbitLeaf.continuous_pt).continuousAt.eventually_lt_const hz).mono
      fun _ hp => hp.le
  filter_upwards [hd,prod_mem_nhds hn hn] with p hp h
  rwa [B.lift_pt hz.le, B.lift_pt h.1,B.lift_pt h.2] at hp

end Chords
end OneSided.Cocycle.StepCharts
