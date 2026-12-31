module

public import OneSided.ProductCoverGeodesic
public import OneSided.LeafLength

/-!
# Intrinsic isometry on each lifted leaf

The intrinsic distance on a slice is the least speed of a path in
that slice, measured using the ambient lifted metric. Identifying a
slice with the original intrinsic leaf preserves precisely this path
distance, even for points separated by many local plaques.
-/

@[expose] public section

open Function Set Metric
open scoped unitInterval
namespace OneSided.ProductCover

/-- All allowed speeds for paths inside a specified subspace. -/
def speeds {X : Type*} [MetricSpace X] (s : Set X) (x y : X) : Set ℝ :=
  {L | ∃ γ : I → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
    (∀ t, γ t ∈ s) ∧ (∀ a b, dist (γ a) (γ b) ≤ L * dist a b)}

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm}

theorem least_speed {X : Type*} [MetricSpace X] {x : M} (p : X → M)
    (hp : ∀ e w, dist (p e) (p w) ≤ dist e w) (s : Set X)
    (i : OrbitLeaf A x → X) (j : X → OrbitLeaf A x)
    (hi : ∀ u v, dist (i u) (i v) ≤ dist u v) (hj : Continuous j)
    (h₁ : ∀ z, i z ∈ s) (h₂ : ∀ e ∈ s, (j e).pt = p e) (h₃ : LeftInverse j i)
    (u v : OrbitLeaf A x) :
    IsLeast (speeds s (i u) (i v)) (dist u v) := by
  constructor
  · obtain ⟨γ,hγ,h₀,h₁',hs⟩ := (u.least_ambient_speed v).1
    exact ⟨i ∘ γ,(LipschitzWith.mk_one hi).continuous.comp hγ,
      congrArg i h₀,congrArg i h₁',fun _ => h₁ _,fun a b =>
        (hi _ _).trans (OrbitLeaf.subarc_bound γ hγ hs a b)⟩
  · rintro L ⟨γ,hγ,h₀,h₁',hc,h⟩
    apply (u.least_ambient_speed v).2
    refine ⟨j ∘ γ,hj.comp hγ,by rw [comp_apply,h₀,h₃ _],
      by rw [comp_apply,h₁',h₃ _],?_⟩
    intro a b
    rw [comp_apply,comp_apply,h₂ _ (hc a),h₂ _ (hc b)]
    exact (hp _ _).trans (h _ _)

namespace Total

variable {h : Continuation A U} {hs : Dynamics.HasTwoSidedShadowing g} {x : M}

/-- The lifted horizontal through e. -/
def stable (e : Total h hs x) : Set (Total h hs x) :=
  {w | w.plane.2 = e.plane.2}

/-- The lifted vertical through e. -/
def unstable (e : Total h hs x) : Set (Total h hs x) :=
  {w | w.plane.1 = e.plane.1}

theorem unique_meet (e w : Total h hs x) :
    e.unstable ∩ w.stable = {e.meet w} := by
  ext v
  change (v.plane.1 = e.plane.1 ∧ v.plane.2 = w.plane.2) ↔ v = _
  exact ⟨fun hv => congrArg mk (Prod.ext hv.1 hv.2),fun hv => by rw [hv]; exact ⟨rfl,rfl⟩⟩

theorem stable_dist_le (e w : Total h hs x) : dist e (w.meet e) ≤ e.ds w :=
  (h.horizontal_cost e.plane w.plane).upper

theorem unstable_dist_le (e w : Total h hs x) : dist e (e.meet w) ≤ e.du w := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  exact (h.vertical_cost B e.plane w.plane).upper

/-- Intrinsic distance along the stable slice. -/
theorem stable_least (e w : Total h hs x) :
    IsLeast (speeds e.stable e (w.meet e)) (e.ds w) := by
  let F := h.horizontal e.plane.2
  let i (z : OrbitLeaf A e.plane.2.pt) : Total h hs x := mk (F.symm z,e.plane.2)
  let j := fun a : Total h hs x => F a.plane.1
  have hi (u v) : dist (i u) (i v) ≤ dist u v := by
    apply ((i u).stable_dist_le (i v)).trans
    change dist (F (F.symm u)) (F (F.symm v)) ≤ _
    rw [F.apply_symm_apply,F.apply_symm_apply]
  have hj : Continuous j := F.continuous.comp (coords h hs x).continuous.fst
  have H₂ (a) (ha : a ∈ e.stable) : (j a).pt = a.proj := by
    change a.plane.2 = e.plane.2 at ha
    change (h.horizontal e.plane.2 a.plane.1).pt = (h.horizontal a.plane.2 a.plane.1).pt
    rw [ha]
  have H := least_speed proj projected e.stable i j hi hj (fun _ => rfl) H₂
    F.apply_symm_apply (F e.plane.1) (F w.plane.1)
  have e₁ : i (F e.plane.1) = e := by simp only [i,F.symm_apply_apply]
  have e₂ : i (F w.plane.1) = w.meet e := by simp only [i,F.symm_apply_apply]; rfl
  rw [e₁,e₂] at H
  exact H

/-- Intrinsic distance along the unstable slice. -/
theorem unstable_least (e w : Total h hs x) :
    IsLeast (speeds e.unstable e (e.meet w)) (e.du w) := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  let F := h.upright B e.plane.1
  let i (z : OrbitLeaf U e.plane.1.pt) : Total h hs x := mk (e.plane.1,F.symm z)
  let j := fun a : Total h hs x => F a.plane.2
  have hi (u v) : dist (i u) (i v) ≤ dist u v := by
    apply ((i u).unstable_dist_le (i v)).trans
    change dist (F (F.symm u)) (F (F.symm v)) ≤ _
    rw [F.apply_symm_apply,F.apply_symm_apply]
  have hj : Continuous j := F.continuous.comp (coords h hs x).continuous.snd
  have H₂ (a) (ha : a ∈ e.unstable) : (j a).pt = a.proj := by
    change a.plane.1 = e.plane.1 at ha
    change (h.upright B e.plane.1 a.plane.2).pt = (h.upright B a.plane.1 a.plane.2).pt
    rw [ha]
  have H := least_speed proj projected e.unstable i j hi hj (fun _ => rfl) H₂
    F.apply_symm_apply (F e.plane.2) (F w.plane.2)
  have e₁ : i (F e.plane.2) = e := by simp only [i,F.symm_apply_apply]
  have e₂ : i (F w.plane.2) = e.meet w := by simp only [i,F.symm_apply_apply]; rfl
  rw [e₁,e₂] at H
  exact H

end Total
end OneSided.ProductCover
