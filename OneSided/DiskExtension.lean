module

public import OneSided.RectangleGerms
public import OneSided.PatchRealization

/-!
# Extending the original map through a short unstable leg

At the common pullback time the bracket supplies a germ, even at a
boundary point. We return the target to time -k by the actual leaf
homeomorphism. Only the local rectangle used here needs a small radius.
-/

@[expose] public section
open Metric Function Set Filter Topology
open scoped OneSided.OrbitLeaf

namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

structure DiskExtension (A : PathAtlas g) (U : PathAtlas g.symm) (ε δ : ℝ) where
  box : LocalRectangle A U
  radius : 4 * box.r ≤ A.γ
  small : ε < box.ε
  bound : ε ≤ box.r
  tail : box.r ≤ δ

theorem DiskExtension.exists_pos (hb : FixedScale A.toOrbitRates U.toOrbitRates) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε > 0, Nonempty (DiskExtension A U ε δ) := by
  obtain ⟨B,hB⟩ := LocalRectangle.exists_small A U hb.shadowing
    (lt_min hδ (show 0 < A.γ/4 from by linarith [A.radius_pos]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hB
  exact ⟨min (B.ε/2) B.r,lt_min (half_pos B.pos) B.r_pos,
    ⟨⟨B,by linarith,(min_le_left _ _).trans_lt (half_lt_self B.pos),min_le_right _ _,h₁.le⟩⟩⟩

namespace RescaledPatch

open OrbitLeaf

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {C : Cocycle (⇑f) E} {S : DiskScales C A U} (a : RescaledPatch S)
    {δ : ℝ}

abbrev target (a : RescaledPatch S) := (power f N).symm^[a.k] a.v

theorem out_pt (z : OrbitLeaf A a.y) :
    (power f N).symm^[a.j-a.k] (a.out z).pt =
      (power f N).symm^[a.j] (a.F z).pt := by
  rw [out,back_pt,← iterate_add_apply,Nat.sub_add_cancel a.lt.le]

theorem extend (R : DiskExtension A U S.ε δ) :
    ∃ G : OrbitLeaf A a.y → OrbitLeaf A a.target,
      Measurable G ∧ EqOn G a.out (closedBall a.x a.u) ∧
        ∀ z ∈ closedBall a.x a.u, ContinuousAt G z ∧
          ∀ᶠ w in 𝓝 z, Reach (power f N).symm U.θ δ ((power f N).symm^[a.j] w.pt)
            ((power f N).symm^[a.j-a.k] (G w).pt) := by
  let T := back A a.target (a.j-a.k)
  let p : OrbitLeaf A a.y → M := fun z => (power f N).symm^[a.j] z.pt
  have hp : Continuous p := ((power f N).symm.continuous.iterate a.j).comp continuous_pt
  have hf : ContinuousOn (T ∘ a.out) (closedBall a.x a.u) :=
    T.continuous.comp_continuousOn ((back A a.v a.k).continuous.comp_continuousOn
      (a.map.continuous.mono a.sub))
  have hl (z) (hz : z ∈ closedBall a.x a.u) :
      Reach (power f N).symm U.θ S.ε (p z) ((T ∘ a.out) z).pt := by
    rw [comp_apply]
    unfold T
    rw [back_pt,a.out_pt]
    exact a.map.legs z (a.sub hz)
  obtain ⟨G,hG,he,hc⟩ := R.box.extend_on_closed R.radius isClosed_closedBall
    ⟨a.x,mem_closedBall_self a.radius.le⟩ hp hf R.small R.bound hl
  refine ⟨T.symm ∘ G,T.symm.continuous.measurable.comp hG,fun z hz => ?_,fun z hz => ?_⟩
  · rw [comp_apply,he hz,comp_apply,T.symm_apply_apply]
  · refine ⟨T.symm.continuous.continuousAt.comp (hc z hz).1,?_⟩
    filter_upwards [(hc z hz).2] with w hw
    rw [comp_apply,← back_pt (a.j-a.k) (T.symm (G w))]
    change Reach _ _ δ (p w) (T (T.symm (G w))).pt
    rw [T.apply_symm_apply]
    exact hw.mono U.nonneg R.tail

end RescaledPatch
end OneSided
