module

public import OneSided.JordanIntegral
public import OneSided.TorusProjection
import OneSided.SpectrumBridgeTorusGroup

/-!
# The induced four-torus automorphism

Use two copies of the standard two-torus. Reduction modulo the integer
lattice is a surjective local homeomorphism, and the integral block
action descends to a continuous additive automorphism.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Topology

abbrev Torus := StandardTorus 2 × StandardTorus 2

def q (z : Space) : Torus := (modOne z.fst.ofLp,modOne z.snd.ofLp)

theorem q_surjective : Surjective q := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := modOne_quotient.surjective a
  obtain ⟨y,rfl⟩ := modOne_quotient.surjective b
  exact ⟨pair (WithLp.toLp 2 x) (WithLp.toLp 2 y),rfl⟩

theorem q_local : IsLocalHomeomorph q := by
  have h : IsLocalHomeomorph (Prod.map modOne modOne :
      RealCoords 2 × RealCoords 2 → Torus) := by
    intro x
    obtain ⟨e,he,he'⟩ := SpectrumBridge.modOne_local x.1
    obtain ⟨g,hg,hg'⟩ := SpectrumBridge.modOne_local x.2
    exact ⟨e.prod g,⟨he,hg⟩,funext fun y => Prod.ext (congrFun he' y.1) (congrFun hg' y.2)⟩
  let π : Plane ≃ₜ RealCoords 2 := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  exact h.comp (((WithLp.homeomorphProd 2 Plane Plane).trans
    (π.prodCongr π)).isLocalHomeomorph)

theorem q_quotient : IsQuotientMap q :=
  IsOpenQuotientMap.isQuotientMap ⟨q_surjective,q_local.continuous,q_local.isOpenMap⟩

theorem q_add (x y : Space) : q (x+y) = q x + q y :=
  Prod.ext (modOne_add x.fst.ofLp y.fst.ofLp) (modOne_add x.snd.ofLp y.snd.ofLp)

theorem q_eq (x y : Space) : q x = q y ↔ grid (x-y) := by
  rw [q,q,Prod.mk.injEq,modOne_eq,modOne_eq]
  rfl

variable (A : SL)

theorem descends : ∃ f : Torus ≃ₜ Torus, ∀ z, f (q z) = q (lift (linear A) z) := by
  apply descend_through_quotient q_quotient (lift (linear A)).toHomeomorph
  intro x y
  change q x = q y ↔ q (lift (linear A) x) = q (lift (linear A) y)
  rw [q_eq,q_eq,← map_sub,grid_iff]

def toral : Torus ≃ₜ Torus := (descends A).choose

theorem toral_apply (z : Space) : toral A (q z) = q (lift (linear A) z) :=
  (descends A).choose_spec z

theorem semiconj : Semiconj q (lift (linear A)) (toral A) :=
  fun z => (toral_apply A z).symm

theorem toral_add (x y : Torus) : toral A (x+y) = toral A x + toral A y := by
  obtain ⟨v,rfl⟩ := q_surjective x
  obtain ⟨w,rfl⟩ := q_surjective y
  rw [← q_add,toral_apply,map_add,q_add,toral_apply,toral_apply]

def automorphism : Torus ≃ₜ+ Torus where
  toFun := toral A
  invFun := (toral A).symm
  left_inv := (toral A).symm_apply_apply
  right_inv := (toral A).apply_symm_apply
  continuous_toFun := (toral A).continuous
  continuous_invFun := (toral A).symm.continuous
  map_add' := toral_add A

end OneSided.Jordan
