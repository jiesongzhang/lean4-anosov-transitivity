module

public import OneSided.Basin
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From orbit brackets to small intrinsic intersections

The ambient metric may be an adapted metric. For the stable leaves we use
their own metrics, which need not be the restrictions of the ambient one.
Compactness turns local bounds on lifts of the closed orbit cores into a
single bound. Forming a bracket in the past then gives any prescribed
intrinsic radius at time zero.
-/

@[expose] public section

open Function Set Metric Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M]

/-- The two intersections in arbitrarily small intrinsic stable balls. -/
def LocalProduct (g : M ≃ₜ M) (S : M → Type) [∀ x, MetricSpace (S x)]
    (o : ∀ x, S x) (incl : ∀ x, S x → M) : Prop :=
  ∀ a (r : ℝ), 0 < r → ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
    ∀ y ∈ U, (∃ z ∈ ball (o y) r, Asymptotic g.symm a (incl y z)) ∧
      ∃ w ∈ ball (o a) r, Asymptotic g.symm y (incl a w)

/-- All forward iterates, including time zero, stay in the specified closed balls. -/
def orbitCore (g : M → M) (γ : ℝ) (x : M) : Set M :=
  {y | ∀ n : ℕ, dist (g^[n] y) (g^[n] x) ≤ γ}

variable {g : M ≃ₜ M} {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- Data for the bracket argument at a single ambient scale. The lift
bound is local on the graph of the stable cores. -/
structure OrbitBrackets (g : M ≃ₜ M) (S : M → Type) [∀ x, MetricSpace (S x)]
    (o : ∀ x, S x) (incl : ∀ x, S x → M) where
  γ : ℝ
  ε : ℝ
  θ : ℝ
  τ : ℝ
  ε_pos : 0 < ε
  θ_nonneg : 0 ≤ θ
  θ_lt : θ < 1
  τ_nonneg : 0 ≤ τ
  τ_lt : τ < 1
  bracket : ∀ x y, dist x y < ε →
    (orbitCore g γ x ∩ orbitCore g.symm γ y).Nonempty
  lift : ∀ p : M × M, p.2 ∈ orbitCore g γ p.1 →
    ∃ R : ℝ, ∀ᶠ q : M × M in 𝓝 p, q.2 ∈ orbitCore g γ q.1 →
      ∃ z : S q.1, incl q.1 z = q.2 ∧ dist z (o q.1) ≤ R
  unstable : ∀ y w, w ∈ orbitCore g.symm γ y → ∀ n : ℕ,
    dist (g.symm^[n] w) (g.symm^[n] y) ≤ τ ^ n * dist w y
  advance : ∀ x, S x → S (g x)
  inclusion : ∀ x z, incl (g x) (advance x z) = g (incl x z)
  contract : ∀ x z, dist (advance x z) (o (g x)) ≤ θ * dist z (o x)

namespace OrbitBrackets

variable (B : OrbitBrackets g S o incl)

/-- A uniform bound follows from local control because the graph of the
closed stable cores is compact. -/
theorem uniform_lift [CompactSpace M] :
    ∃ R : ℝ, ∀ x w, w ∈ orbitCore g B.γ x →
      ∃ z : S x, incl x z = w ∧ dist z (o x) ≤ R := by
  let K := {p : M × M | p.2 ∈ orbitCore g B.γ p.1}
  have hc : IsCompact K := by
    apply IsClosed.isCompact
    change IsClosed {p : M × M | ∀ n : ℕ, dist (g^[n] p.2) (g^[n] p.1) ≤ B.γ}
    rw [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le
      (((g.continuous.iterate n).comp continuous_snd).dist
        ((g.continuous.iterate n).comp continuous_fst)) continuous_const
  let U := fun R : ℝ => interior {p : M × M | p ∈ K →
    ∃ z : S p.1, incl p.1 z = p.2 ∧ dist z (o p.1) ≤ R}
  have hu : Monotone U := by
    intro R T h
    apply interior_mono
    intro p hp hK
    obtain ⟨z, hz, hd⟩ := hp hK
    exact ⟨z, hz, hd.trans h⟩
  have hcov : K ⊆ ⋃ R, U R := by
    intro p hp
    obtain ⟨R,hR⟩ := B.lift p hp
    exact mem_iUnion.mpr ⟨R, mem_interior_iff_mem_nhds.mpr hR⟩
  obtain ⟨R,hR⟩ := hc.elim_directed_cover U (fun _ => isOpen_interior) hcov hu.directed_le
  exact ⟨R, fun x w hw => interior_subset (hR (show (x,w) ∈ K from hw)) hw⟩

/-- Moving a lifted point forward keeps its ambient image and contracts
its intrinsic distance to the center. -/
theorem advance_iterate (n : ℕ) (x : M) (z : S x) :
    ∃ w : S (g^[n] x), incl (g^[n] x) w = g^[n] (incl x z) ∧
      dist w (o (g^[n] x)) ≤ B.θ ^ n * dist z (o x) := by
  induction n with
  | zero => exact ⟨z, rfl, by rw [pow_zero, one_mul]; exact le_rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, hd⟩ := ih
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact ⟨B.advance _ w, by rw [B.inclusion, hw],
      (B.contract _ _).trans (mul_le_mul_of_nonneg_left hd B.θ_nonneg)⟩

/-- Backward asymptotics of a point in the unstable core and its center. -/
theorem backward {y w : M} (hw : w ∈ orbitCore g.symm B.γ y) :
    Asymptotic g.symm y w := by
  have hlim : Tendsto (fun n : ℕ => B.τ ^ n * dist w y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one B.τ_nonneg B.τ_lt).mul_const
      (dist w y)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm _ _).le.trans (B.unstable y w hw n)) hlim

/-- Pull the centers back by a common finite time. The two orders of the
bracket give the two intersections required by the basin argument. -/
theorem localProduct [CompactSpace M] (B : OrbitBrackets g S o incl) :
    LocalProduct g S o incl := by
  intro a r hr
  obtain ⟨R,hR⟩ := B.uniform_lift
  have hlim : Tendsto (fun n : ℕ => B.θ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one B.θ_nonneg B.θ_lt).mul_const R
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
  have hprod (x y : M) (hxy : dist (g.symm^[n] x) (g.symm^[n] y) < B.ε) :
      ∃ z ∈ ball (o x) r, Asymptotic g.symm y (incl x z) := by
    obtain ⟨w,hw,hu⟩ := B.bracket _ _ hxy
    obtain ⟨z,hz,hd⟩ := hR _ _ hw
    have hback : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
    have hforw : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
    have h := B.advance_iterate n _ z
    rw [hback.iterate n x, hz] at h
    obtain ⟨z',hz',hd'⟩ := h
    refine ⟨z', mem_ball.mpr (lt_of_le_of_lt
      (hd'.trans (mul_le_mul_of_nonneg_left hd (pow_nonneg B.θ_nonneg n))) hn), ?_⟩
    rw [hz']
    unfold Asymptotic
    apply (tendsto_add_atTop_iff_nat n).mp
    simp only [iterate_add_apply, hforw.iterate n w]
    exact B.backward hu
  refine ⟨g.symm^[n] ⁻¹' ball (g.symm^[n] a) B.ε,
    isOpen_ball.preimage (g.symm.continuous.iterate n), mem_ball_self B.ε_pos, ?_⟩
  intro y hy
  exact ⟨hprod y a hy, hprod a y ((dist_comm _ _).trans_lt hy)⟩

end OrbitBrackets
end OneSided
