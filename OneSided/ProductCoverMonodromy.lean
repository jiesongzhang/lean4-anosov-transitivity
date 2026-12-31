module

public import OneSided.ProductCoverConjugacy

/-!
# Naturality for a lift that fixes the chosen point

The based return of a lifted loop represents the inverse of the
associated deck transformation, due to the composition convention
for the fundamental group. Lifting the image loop identifies the
two actions on the nose.
-/

@[expose] public section
noncomputable section
open Function Set
open scoped unitInterval
namespace OneSided.ProductCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {f : M ≃ₜ M} {F : X ≃ₜ X} {x : M}
    {θ : deck p ≃* deck p}

def basedDeck (hp : IsCoveringMap p) (ho : Surjective p) (e : p ⁻¹' {x}) :
    FundamentalGroup M x ≃* deck p :=
  ((deck_quotient hp ho).fundamentalGroupEquiv e).trans (MulEquiv.inv' _).symm

def basedMap (f : M ≃ₜ M) {x : M} (hx : f x = x) :
    FundamentalGroup M x →* FundamentalGroup M x :=
  FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(M,M)) hx

theorem basedDeck_natural (hp : IsCoveringMap p) (ho : Surjective p)
    (hf : Semiconj p F f) (hx : f x = x) (e : p ⁻¹' {x}) (he : F e = e)
    (ht : ∀ a z, F (a • z) = θ a • F z) :
    Semiconj (basedDeck hp ho e) (basedMap f hx) θ := by
  intro a
  suffices ∀ γ : Path x x, basedDeck hp ho e (basedMap f hx (.of (.mk γ))) =
      θ (basedDeck hp ho e (.of (.mk γ))) by
    change basedDeck hp ho e (basedMap f hx (.of a.toPath)) =
      θ (basedDeck hp ho e (.of a.toPath))
    generalize a.toPath = b
    obtain ⟨γ⟩ := b
    exact this γ
  intro γ
  let Γ := hp.liftPath γ e (γ.source.trans e.2.symm)
  have hΓ : p ∘ Γ = γ := hp.liftPath_lifts ..
  have h₀ : Γ 0 = e := hp.liftPath_zero ..
  have h₁ : p (Γ 1) = p e := (congrFun hΓ 1).trans (γ.target.trans e.2.symm)
  obtain ⟨d,hd⟩ := deck_transitive hp h₁
  let L := deck_quotient hp ho
  have hγ : L.fundamentalGroupEquiv e (.of (.mk γ)) = .op d :=
    L.fundamentalGroupToMulOpposite_apply_mk_eq hΓ h₀ hd.symm
  let δ : Path x x := (γ.map f.continuous).cast hx.symm hx.symm
  let Δ : C(I,X) := ⟨F ∘ Γ,F.continuous.comp Γ.continuous⟩
  have hΔ : p ∘ Δ = δ := funext fun t => (hf _).trans (congrArg f (congrFun hΓ t))
  have h₀' : Δ 0 = e := (congrArg F h₀).trans he
  have h₁' : Δ 1 = θ d • e.val := by
    change F (Γ 1) = _
    rw [← hd,ht,he]
  have hδ : L.fundamentalGroupEquiv e (.of (.mk δ)) = .op (θ d) :=
    L.fundamentalGroupToMulOpposite_apply_mk_eq hΔ h₀' h₁'
  rw [basedMap,FundamentalGroup.mapOfEq_apply]
  change (L.fundamentalGroupEquiv e (.of (.mk δ))).unop⁻¹ =
    θ ((L.fundamentalGroupEquiv e (.of (.mk γ))).unop⁻¹)
  rw [hγ,hδ,map_inv]
  rfl

end OneSided.ProductCover
