module

public import OneSided.CoverTransport

/-!
# From a common action on deck groups to a conjugacy on any universal cover

The geometry of the source cover is obtained from quantitative stable
transport. Only the topology of the given universal cover is retained.
-/

@[expose] public section
open Function
namespace OneSided.ProductCover
variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} {f : M ≃ₜ M} {F : E ≃ₜ E}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MulAction (deck p) Y] [IsIsometricSMul (deck p) Y]
    {θ : deck p ≃* deck p} {U : Y ≃ₜ Y}

theorem HasQuantitativePower.conjugacy (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hp : IsCoveringMap p) (hf : Semiconj p F f)
    (ht : ∀ g x, F (g • x) = θ g • F x) (B : OrbitNet (deck p) Y)
    (hu : ∀ g y, U (g • y) = θ g • U y) (ex : BoundedExpansive U) (sh : GlobalShadow U) :
    ∃ T : E ≃ₜ Y, Semiconj T F U ∧ ∀ g : deck p, ∀ x, T (g • x) = g • T x := by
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
  obtain ⟨W,hw,hw',-⟩ := A.conjugacy B heq hu prod ex sh
  refine ⟨T.trans W,fun a => ?_,fun g a => ?_⟩
  · exact (congrArg W (hg a).symm).trans (hw _)
  · exact (congrArg W (he g a).symm).trans (hw' _ _)

end OneSided.ProductCover
