module

public import OneSided.BlockRemainder
public import OneSided.BlockSettings

/-!
# Constructing the chords for nonlinear holonomy

The horizontal coordinate of the canonical lift works for every
positive power. The lower bound for the image chord lets us normalize
its nonlinear error by its own length. This uses only the ambient
inverse Lipschitz estimate and the one-step horizontal Taylor estimate.
-/

@[expose] public section
open Function Set
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {C : Cocycle (⇑f) E} {H : C.StepCharts} {N : ℕ}

theorem HolderChords.exists_chords (G : B.HolderChords H.J)
    (P : B.StableModel) (hC : C.step = B.stable) (hf : LocallyLipschitz f)
    (hN : 0 < N) (A : PathAtlas (power f N)) :
    ∃ W : H.Chords A, ∀ x y, W.v x y = (P.coord x y).1 := by
  obtain ⟨δ,L,hδ,hL,h⟩ := G.accumulated P hf hN
  let ρ := min δ (min A.γ G.r)
  let K := max (max 1 G.K) (max B.A (L * (A.H * B.A)))
  have h₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : G.K ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : B.A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : L * (A.H * B.A) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have shrink {x z} (hz : z ∈ orbitCore (power f N) ρ x) :
      z ∈ orbitCore (power f N) δ x := fun n => (hz n).trans (min_le_left _ _)
  have hb {x z} (hz : z ∈ orbitCore (power f N) ρ x) : P.CoordinateBounds G.r x z :=
    (h x z (shrink hz)).1 0
  refine ⟨{
    v := fun x z => (P.coord x z).1
    ρ := ρ
    α := G.α
    K := K
    pos := lt_min hδ (lt_min A.radius_pos G.radius)
    small := (min_le_right _ _).trans (min_le_left _ _)
    positive := G.positive
    bound := h₁
    lower := fun x z hz => (hb hz).lower.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
    error := ?_
    compare := ?_ },fun x y => rfl⟩
  · intro x z hz
    obtain ⟨hu,hd⟩ := h x z (shrink hz)
    have hinv := A.inverse (power f N x) (power f N z)
    rw [(power f N).symm_apply_apply,(power f N).symm_apply_apply] at hinv
    have he : dist x z ≤ A.H * (B.A * ‖(P.coord (f^[N] x) (f^[N] z)).1‖) :=
      hinv.trans (mul_le_mul_of_nonneg_left (hu N).lower (zero_le_one.trans A.H_ge))
    rw [Cocycle.block,hC,Nat.mul_one]
    refine hd.trans ((mul_le_mul_of_nonneg_left he
      (mul_nonneg hL (Real.rpow_nonneg dist_nonneg _))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg dist_nonneg _)) (norm_nonneg _))
    change _ ≤ _ * ‖(P.coord (f^[N] x) (f^[N] z)).1‖
    exact le_of_eq (by ring)
  · intro x z y w hz hw hxy _
    have hu := G.compare x y (P.coord x z) (P.coord y w) (hb hz).small (hb hw).small
      (hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [(hb hz).lift,(hb hw).lift] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right h₂
      (Real.rpow_nonneg (add_nonneg dist_nonneg dist_nonneg) _))

namespace Settings

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  (D : B.Settings) (G : B.HolderChords D.J)

/-- No further input is needed for the short-chord estimates at the
power selected by the intrinsic atlas construction. -/
noncomputable def chords : D.frames.Chords D.A :=
  (G.exists_chords (H := D.frames) B.stable_model.some rfl
    D.lip D.iterate.positive D.A).choose

theorem chords_apply (x y : M) :
    (D.chords G).v x y = (B.stable_model.some.coord x y).1 :=
  (G.exists_chords (H := D.frames) B.stable_model.some rfl
    D.lip D.iterate.positive D.A).choose_spec x y

theorem chords_diff (x y : M) :
    (D.chords G).v x y =
      (B.leafDifferential D.metric D.iterate.positive D.A D.J D.regular).coord x y -
      (B.leafDifferential D.metric D.iterate.positive D.A D.J D.regular).coord x x := by
  rw [D.chords_apply]
  change _ = (B.stable_model.some.coord x y).1 - (B.stable_model.some.coord x x).1
  rw [StableModel.coord_center,Prod.fst_zero,sub_zero]

end Settings
end OneSided.BlockCharts
