module

public import OneSided.Bracket
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Limits of paths with contracting forward images

Pointwise compactness of the full function space suffices. The endpoint
equations and each two-point speed bound are closed in this topology.
-/

@[expose] public section

open Set Metric Function unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M]

/-- A path whose forward images have specified Lipschitz bounds. -/
def OrbitPath (g : M ≃ₜ M) (θ L : ℝ) (x y : M) (c : I → M) : Prop :=
  c 0 = x ∧ c 1 = y ∧ ∀ (n : ℕ) (s t : I),
    dist (g^[n] (c s)) (g^[n] (c t)) ≤ θ ^ n * L * dist s t

/-- Reachability with a common bound on the rescaled speeds. -/
def Reach (g : M ≃ₜ M) (θ L : ℝ) (x y : M) : Prop := ∃ c, OrbitPath g θ L x y c

/-- Both the speed bound and the endpoints may vary in the limit. -/
theorem reach_closed [CompactSpace M] (g : M ≃ₜ M) (θ : ℝ) :
    IsClosed {p : ℝ × M × M | Reach g θ p.1 p.2.1 p.2.2} := by
  let F := {p : (ℝ × M × M) × (I → M) | OrbitPath g θ p.1.1 p.1.2.1 p.1.2.2 p.2}
  have ev (s : I) : Continuous (fun p : (ℝ × M × M) × (I → M) => p.2 s) :=
    (continuous_apply s).comp continuous_snd
  have hc : IsClosed F := by
    unfold F OrbitPath
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_eq (ev 0) continuous_fst.snd.fst).inter
      ((isClosed_eq (ev 1) continuous_fst.snd.snd).inter
        (isClosed_iInter fun n => isClosed_iInter fun s => isClosed_iInter fun t => ?_))
    exact isClosed_le (((g.continuous.iterate n).comp (ev s)).dist
      ((g.continuous.iterate n).comp (ev t)))
        ((continuous_const.mul continuous_fst.fst).mul continuous_const)
  have eq : {p : ℝ × M × M | Reach g θ p.1 p.2.1 p.2.2} = Prod.fst '' F := by
    ext p
    constructor
    · rintro ⟨c,hc'⟩
      exact ⟨(p,c),hc',rfl⟩
    · rintro ⟨⟨p,c⟩,hp,rfl⟩
      exact ⟨c,hp⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hc

end OneSided
