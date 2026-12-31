module

public import OneSided.OrbitCounting
public import OneSided.ProductCoverPolynomial
public import Mathlib.Data.Set.Card

/-!
# Polynomial bounds on a fiber of the product covering

We count endpoints of lifted paths with bounded projected speed.
The bracket with the starting point embeds the relevant part of a fiber
into a two-sided set of orbit tails. Both constants are uniform in the
fiber and in the starting point.
-/

@[expose] public section
noncomputable section
open Function Set Metric
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M]

/-- A continuous lifted path with an ambient speed bound. -/
def LiftBall {E : Type*} [TopologicalSpace E] (p : E → M) (o : E) (D : ℝ) : Set E :=
  {e | ∃ γ : I → E, Continuous γ ∧ γ 0 = o ∧ γ 1 = e ∧
    ∀ s t, dist (p (γ s)) (p (γ t)) ≤ D * dist s t}

/-- A bound on all finite samples implies genuine finiteness. -/
theorem finite_count {E : Type*} {s : Set E} {R : ℝ}
    (h : ∀ t : Finset E, (∀ x ∈ t, x ∈ s) → (t.card : ℝ) ≤ R) :
    s.Finite ∧ (s.ncard : ℝ) ≤ R := by
  have hc (v : Set E) (hv : v ⊆ s) (hf : v.Finite) : (v.ncard : ℝ) ≤ R := by
    rw [ncard_eq_toFinset_card v hf]
    exact h hf.toFinset (fun _ hx => hv (hf.mem_toFinset.mp hx))
  have hf : s.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt R
    obtain ⟨v,hv,hf,he⟩ := Infinite.exists_subset_ncard_eq hi n
    apply hn.not_ge
    rw [← he]
    exact hc v hv hf
  exact ⟨hf,hc _ (Subset.refl _) hf⟩

variable [CompactSpace M] {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}
    {x : M}
namespace Continuation
variable (h : Continuation A U)

/-- The bracket projected to the base distinguishes all points of any
one fiber, even though the projection itself identifies them. -/
theorem distinguish_fiber (B : LocalRectangle A U) (o e w : Plane A U x)
    (hy : h.project x e = h.project x w)
    (hz : h.project x (bracket o e) = h.project x (bracket o w)) : e = w := by
  have hv : e.2 = w.2 := (h.upright B o.1).injective (OrbitLeaf.ext hz)
  have hu : e.1 = w.1 := by
    apply (h.horizontal w.2).injective
    apply OrbitLeaf.ext
    change (h.horizontal e.2 e.1).pt = (h.horizontal w.2 w.1).pt at hy
    rwa [hv] at hy
  exact Prod.ext hu hv

theorem bracket_tails (B : LocalRectangle A U) (o e : Plane A U x) {R : ℝ}
    (hs : h.du o e + h.ds e o ≤ R) :
    TwoTails A U (h.project x e) (h.project x o) R (h.project x (bracket o e)) := by
  rw [h.du_eq B,ds] at hs
  exact ⟨((h.horizontal e.2 e.1).reach_dist (h.horizontal e.2 o.1)).symm.mono A.nonneg
    ((le_add_of_nonneg_left dist_nonneg).trans hs),
    ((h.upright B o.1 o.2).reach_dist (h.upright B o.1 e.2)).symm.mono U.nonneg
      ((le_add_of_nonneg_right dist_nonneg).trans hs)⟩

/-- A purely metric version of the counting step. -/
theorem fiber_count (B : LocalRectangle A U) {C q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (legs : ∀ {x : M} {γ : I → Plane A U x} {D : ℝ}, h.Arc γ D → ∀ s t,
      h.du (γ s) (γ t) + h.ds (γ t) (γ s) ≤ C * (1+D)^q) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧ ∀ {x : M} (o : Plane A U x) (y : M) (D : ℝ), 0 ≤ D →
      let s := LiftBall (h.project x) o D ∩ h.project x ⁻¹' {y}
      s.Finite ∧ (s.ncard : ℝ) ≤ K * (1+D)^a := by
  classical
  obtain ⟨k,p,hk,hp,count⟩ := count_two_tails A U
  refine ⟨k * (1+C)^p,q*p,by positivity,by positivity,?_⟩
  intro x o y D hD
  apply finite_count
  intro t ht
  let v := fun e => h.project x (bracket o e)
  have hy {e} (he : e ∈ t) : h.project x e = y := (ht e he).2
  have hin : InjOn v (↑t : Set _) := by
    intro e he w hw
    exact h.distinguish_fiber B o e w ((hy he).trans (hy hw).symm)
  let R := (1+C)*(1+D)^q
  have h1 : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC.le)
      (Real.one_le_rpow (le_add_of_nonneg_right hD) hq.le)
  have hb : ∀ z ∈ t.image v, TwoTails A U y (h.project x o) R z := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨γ,hγ,h0,hend,hs⟩ := (ht e he).1
    have hh := legs (γ := γ) (D := D) ⟨hγ,hD,hs⟩ 0 1
    rw [h0,hend] at hh
    rw [← hy he]
    exact h.bracket_tails B o e (hh.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)))
  have hcard := count y _ R h1 _ hb
  rw [Finset.card_image_of_injOn hin] at hcard
  unfold R at hcard
  rwa [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    ← mul_assoc] at hcard

end Continuation
end OneSided.ProductCover
