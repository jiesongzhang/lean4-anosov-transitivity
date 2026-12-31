module

public import OneSided.MalcevRepPolynomial
public import OneSided.SpectrumBridgeInteger

/-!
# The dimension invariant of a finitely generated nilpotent group

The real dimension is independent of the chosen completion, additive
for short exact sequences and unchanged by passing to finite-index
subgroups. It vanishes exactly for finite groups. For a free abelian
group it is its usual rank, giving the Hirsch length computation by
successive cyclic factors.
-/

@[expose] public section
noncomputable section
namespace OneSided
open Function Set

namespace RealCompletion

variable {Γ : Type*} [Group Γ] (C : RealCompletion Γ)

theorem dim_zero_iff : C.d = 0 ↔ Finite Γ := by
  constructor
  · intro h
    have hs : Subsingleton (RealCoords C.d) := by rw [h]; infer_instance
    have hk (a : Γ) : a ∈ C.i.ker :=
      C.chart.Exp.symm.injective (Subsingleton.elim _ _)
    have := C.finite
    exact Finite.of_injective (fun a => (⟨a,hk a⟩ : C.i.ker))
      (fun _ _ he => congrArg Subtype.val he)
  · intro h
    have hz (g : Γ) : C.chart.Exp.symm (C.i g) ∈ (⊥ : Submodule ℝ (RealCoords C.d)) := by
      have he := MonoidHom.mem_ker.mp ((C.mem_kernel_iff g).mpr (isOfFinOrder_of_finite g))
      rw [he,C.chart.log_one]
      exact Submodule.zero_mem _
    have he := (Submodule.mem_bot ℝ).mp (C.chart.log_span C.i C.cover _ hz 1)
    by_contra hn
    let j : Fin C.d := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact one_ne_zero (α := ℝ) (congrFun he j)

/-- Coordinatewise inclusion of the integer lattice in a real vector group. -/
def gridMap (n : ℕ) : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ℝ) where
  toFun a := Multiplicative.ofAdd (SpectrumBridge.Integer.cast a.toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    exact Int.cast_zero
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    ext i
    exact Int.cast_add _ _

def grid (n : ℕ) : RealCompletion (Multiplicative (Fin n → ℤ)) where
  G := Multiplicative (Fin n → ℝ)
  d := n
  chart := SpectrumBridge.Integer.chart n
  i := gridMap n
  finite := by
    have hinj : Injective (gridMap n) := fun _ _ h =>
      Multiplicative.toAdd.injective (SpectrumBridge.Integer.cast_injective
        (Multiplicative.ofAdd.injective h))
    rw [(MonoidHom.ker_eq_bot_iff _).mpr hinj]
    infer_instance

  discrete := by
    let e := (SpectrumBridge.Integer.chart n).Exp.symm
    apply ((MalcevRep.discrete_grid n).preimage e.continuous.continuousOn e.injective).mono
    rintro _ ⟨g,rfl⟩ i
    exact ⟨g.toAdd i,rfl⟩
  cover := by
    refine ⟨Homeomorph.ofAdd '' (Icc (0 : Fin n → ℝ) 1),
      isCompact_Icc.image Homeomorph.ofAdd.continuous,fun y => ?_⟩
    let z : Fin n → ℤ := fun i => ⌊y.toAdd i⌋
    let x : Fin n → ℝ := fun i => Int.fract (y.toAdd i)
    refine ⟨Multiplicative.ofAdd z,Multiplicative.ofAdd x,⟨x,⟨fun _ =>
      Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩,rfl⟩,?_⟩
    apply Multiplicative.toAdd.injective
    exact funext fun i => Int.floor_add_fract (y.toAdd i)

theorem dim_free {n : ℕ} (e : Γ ≃* Multiplicative (Fin n → ℤ)) : C.d = n :=
  C.dim_eq (grid n) e

theorem dim_finiteIndex {N : Subgroup Γ} [N.FiniteIndex] (D : RealCompletion N) :
    D.d = C.d := by
  apply D.dim_eq_of_isogeny C N.subtype
  · rw [(MonoidHom.ker_eq_bot_iff _).mpr N.subtype_injective]
    infer_instance
  · have he : N.subtype.range = N := by
      ext g
      exact ⟨by rintro ⟨a,rfl⟩; exact a.property,fun h => ⟨⟨g,h⟩,rfl⟩⟩
    rw [he]
    infer_instance

end RealCompletion

variable (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]

def malcevRank : ℕ := (Classical.choice (RealCompletion.exists_completion Γ)).d

theorem malcevRank_eq (C : RealCompletion Γ) : malcevRank Γ = C.d :=
  (Classical.choice (RealCompletion.exists_completion Γ)).dim_eq C (MulEquiv.refl Γ)

theorem malcevRank_eq_zero : malcevRank Γ = 0 ↔ Finite Γ :=
  (Classical.choice (RealCompletion.exists_completion Γ)).dim_zero_iff

variable {Γ} {Δ Λ : Type} [Group Δ] [Group.FG Δ] [Group.IsNilpotent Δ]
    [Group Λ] [Group.FG Λ] [Group.IsNilpotent Λ]

theorem malcevRank_add (g : Λ →* Γ) (f : Γ →* Δ)
    (he : g.range = f.ker) (hg : Finite g.ker) (hf : f.range.FiniteIndex) :
    malcevRank Δ + malcevRank Λ = malcevRank Γ :=
  (Classical.choice (RealCompletion.exists_completion Γ)).dim_add
    (Classical.choice (RealCompletion.exists_completion Δ))
    (Classical.choice (RealCompletion.exists_completion Λ)) g f he hg hf

theorem malcevRank_free {n : ℕ} (e : Γ ≃* Multiplicative (Fin n → ℤ)) :
    malcevRank Γ = n :=
  (Classical.choice (RealCompletion.exists_completion Γ)).dim_free e

theorem malcevRank_finiteIndex (N : Subgroup Γ) [N.FiniteIndex] [Group.FG N] :
    malcevRank N = malcevRank Γ :=
  (Classical.choice (RealCompletion.exists_completion Γ)).dim_finiteIndex
    (Classical.choice (RealCompletion.exists_completion N))

theorem malcevRank_coordinates (C : MalcevRep.Coordinates (⊤ : Subgroup Γ)) :
    malcevRank Γ = C.d :=
  malcevRank_eq Γ C.completion

end OneSided
