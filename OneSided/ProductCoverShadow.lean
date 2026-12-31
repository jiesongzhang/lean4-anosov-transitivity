module

public import OneSided.UniversalConjugacy
public import OneSided.ProductCoverTracking
public import OneSided.SpectrumBridgeSource

/-!
# Global shadowing on the universal covering

Combining the arbitrary-exponent estimates with block tracking proves
global shadowing at the original time scale. Matching orbits in the
reverse direction then bounds the diameter of every class of orbits
staying at bounded distance, in any model for the deck action.
-/

@[expose] public section
open Function
namespace OneSided.ProductCover

section
variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ} [PreconnectedSpace M]

theorem Total.global_shadow (hr : 0 < r) (Q : Quantitative A U r)
    {N : ℕ} (hN : 0 < N) {f : M ≃ₜ M} (hg : power f N = g)
    {F : Total h hs x ≃ₜ Total h hs x} (hf : Semiconj Total.proj F f) :
    GlobalShadow F := by
  have hh : Semiconj Total.proj (power F N) g := hg ▸ hf.iterate_right N
  let _ := Total.proper h hs hr Q x
  exact shadow_of_power (Total.lift_linear hr Q hf) hN (SpectrumBridge.source_shadow
    (power F N) (Total.lift_linear hr Q hh) (Total.tracking hr Q hh))

end

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} {f : M ≃ₜ M} {F : E ≃ₜ E}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MulAction (deck p) Y] [IsIsometricSMul (deck p) Y]
    {θ : deck p ≃* deck p} {U : Y ≃ₜ Y}

theorem HasQuantitativePower.uniform_bound (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hp : IsCoveringMap p) (hf : Semiconj p F f)
    (ht : ∀ g x, F (g • x) = θ g • F x) (B : OrbitNet (deck p) Y)
    (hu : ∀ g y, U (g • y) = θ g • U y) :
    ∃ C : ℝ, ∀ y z : Y, (∃ R : ℝ, ∀ n : ℤ, dist ((U^n) y) ((U^n) z) ≤ R) →
      dist y z ≤ C := by
  obtain ⟨L,r,hr,Q⟩ := H
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  let x := p e
  let h := Q.continuation hr
  let hs := L.pair.fixed.shadowing
  let Z := Total h hs x
  let q : Z → M := Total.proj
  obtain ⟨ho,hq,hc⟩ := Total.universal h hs x hb
  have : ProperSpace Z := Total.proper h hs hr Q x
  obtain ⟨D⟩ := orbitNet hq ho (show Z from ⟨(OrbitLeaf.center _ x,OrbitLeaf.center _ x)⟩)
  obtain ⟨T,hT⟩ := universal_change hp hq ho
  let i := transportDeck T hT
  let _ := MulAction.compHom Z i.toMonoidHom
  have : IsIsometricSMul (deck p) Z := OrbitNet.pull_isometric i
  obtain ⟨A⟩ := D.pull i
  have he (g : deck p) (a : E) : g • T a = T (g • a) := transport_apply T hT g a
  let G : Z ≃ₜ Z := (T.symm.trans F).trans T
  have hg (a : E) : G (T a) = T (F a) := by simp [G]
  have hl : Semiconj q G f := by
    intro z
    obtain ⟨a,rfl⟩ := T.surjective z
    rw [hg]; exact (hT _).trans ((hf _).trans (congrArg f (hT _).symm))
  have prod : BoundedProduct G := Total.bounded_product hr Q L.positive rfl hl
  have heq (g : deck p) (z : Z) : G (g • z) = θ g • G z := by
    obtain ⟨a,rfl⟩ := T.surjective z
    rw [he,hg,hg,ht,he]
  have sh : GlobalShadow G := Total.global_shadow hr Q L.positive rfl hl
  obtain ⟨W,hw,ha⟩ := B.matching A hu heq prod.expansive sh
  obtain ⟨C,hC⟩ := ha.backward 0
  refine ⟨C,?_⟩
  rintro y z ⟨R,hR⟩
  obtain ⟨K,hK⟩ := ha.forward R
  have he' : W y = W z := by
    refine prod.expansive _ _ ⟨K,fun n => ?_⟩
    rw [← matched_iterates hw,← matched_iterates hw]
    exact hK _ _ (hR n)
  exact hC y z (by rw [he',dist_self])

end OneSided.ProductCover
