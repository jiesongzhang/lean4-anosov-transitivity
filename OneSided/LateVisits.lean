module

public import OneSided.CoreDecay
public import OneSided.CoreTrap
public import OneSided.MinimalSaturated

/-!
# Late visits on a minimal stable-saturated set

Fix p in a minimal closed invariant stable-saturated set K. We look at points
x from whose every neighborhood there are arbitrarily long orbit segments
in K ending arbitrarily close to p. The freedom to shrink the neighborhood
of p gives room to perturb the endpoint by a bracket. This proves stable
saturation and hence, by minimality, the visiting property on all of K.
-/

@[expose] public section

open Function Set Metric Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {K : Set M} {p : M}

namespace SaturatedCore

theorem backward_mem (hK : SaturatedCore g K) (hp : p ∈ K) (n : ℕ) : g.symm^[n] p ∈ K := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [iterate_succ_apply', ← hK.2.2.1, g.apply_symm_apply]
    exact ih

theorem forward_mem (hK : SaturatedCore g K) (hp : p ∈ K) (n : ℕ) : g^[n] p ∈ K := by
  induction n with
  | zero => exact hp
  | succ n ih => rwa [iterate_succ_apply', hK.2.2.1]

end SaturatedCore

/-- The starting points of arbitrarily late visits to neighborhoods of p,
allowing an arbitrarily small perturbation of the starting point inside K. -/
def lateSet (g : M ≃ₜ M) (K : Set M) (p : M) : Set M :=
  {x | ∀ U : Set M, IsOpen U → x ∈ U → ∀ V : Set M, IsOpen V → p ∈ V →
    ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ U ∩ K, g^[n] z ∈ V}

namespace lateSet

theorem closed : IsClosed (lateSet g K p) := by
  apply isClosed_of_closure_subset
  intro x hx U hu hxu V hv hp N
  obtain ⟨_,hyu,hy⟩ := _root_.mem_closure_iff.mp hx U hu hxu
  exact hy U hu hyu V hv hp N

theorem subset (hK : SaturatedCore g K) : lateSet g K p ⊆ K := by
  intro x hx
  by_contra h
  obtain ⟨_,_,_,⟨hz,hz'⟩,_⟩ := hx Kᶜ hK.1.isOpen_compl h univ isOpen_univ (mem_univ _) 0
  exact hz hz'

theorem nonempty [CompactSpace M] (hK : SaturatedCore g K) (hp : p ∈ K) :
    (lateSet g K p).Nonempty := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace
    (Filter.map (fun n : ℕ => g.symm^[n] p) atTop)
  have h : MapClusterPt x atTop (fun n : ℕ => g.symm^[n] p) := hx
  refine ⟨x, ?_⟩
  intro U hu hxu V _ hpv N
  have hu' : ∃ᶠ n : ℕ in atTop, g.symm^[n] p ∈ U :=
    h.frequently (p := (· ∈ U)) (hu.mem_nhds hxu)
  obtain ⟨n,hn,hn'⟩ := (hu'.and_eventually (eventually_ge_atTop N)).exists
  refine ⟨n,hn',_,⟨hn,hK.backward_mem hp n⟩,?_⟩
  rwa [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]

theorem invariant (hK : SaturatedCore g K) (x : M) :
    g x ∈ lateSet g K p ↔ x ∈ lateSet g K p := by
  constructor
  · intro hx U hu hxu V hv hp N
    obtain ⟨n,hn,z,⟨hz,hz'⟩,he⟩ := hx (g.symm ⁻¹' U) (hu.preimage g.symm.continuous)
      (by simpa) V hv hp N
    refine ⟨n+1, Nat.le.step hn, g.symm z, ⟨hz, hK.backward_mem hz' 1⟩, ?_⟩
    rwa [iterate_succ_apply, g.apply_symm_apply]
  · intro hx U hu hxu V hv hp N
    obtain ⟨n,hn,z,⟨hz,hz'⟩,he⟩ := hx (g ⁻¹' U) (hu.preimage g.continuous) hxu V hv hp (N+1)
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨n, Nat.le_of_succ_le_succ hn, g z, ⟨hz,(hK.2.2.1 z).mpr hz'⟩, ?_⟩
      rwa [iterate_succ_apply] at he

/-- Uniform shrinking in both directions suffices for stable saturation. -/
theorem saturated_of_uniform {γ ε : ℝ} (B : UniformBrackets g γ ε)
    (hf : CoreDecay g γ) (hK : SaturatedCore g K)
    (x : M) (hx : x ∈ lateSet g K p) (y : M) (hy : Asymptotic g y x) :
    y ∈ lateSet g K p := by
  intro U hu hyu V hv hpv N
  obtain ⟨a,ha,hu'⟩ := Metric.isOpen_iff.mp hu _ hyu
  obtain ⟨b,hb,hv'⟩ := Metric.isOpen_iff.mp hv _ hpv
  obtain ⟨j,hj⟩ := B.backward ha
  -- Wait for x and y to be close, and for the backward error to fit in U.
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop j).and
    (hy.eventually_lt_const B.ε_pos)).exists
  obtain ⟨k,hk⟩ := hf (half_pos hb)
  have hxm : x ∈ g^[m] ⁻¹' ball (g^[m] y) ε :=
    mem_ball.mpr ((dist_comm _ _).trans_lt hm')
  obtain ⟨n,hn,z,⟨hz,hzk⟩,hend⟩ := hx _ (isOpen_ball.preimage (g.continuous.iterate m))
    hxm _ isOpen_ball (mem_ball_self (half_pos hb)) (max N (k+m))
  obtain ⟨w,hw,hw'⟩ := B.bracket (g^[m] z) (g^[m] y) (mem_ball.mp hz)
  have hwk := hK.2.2.2 _ (hK.forward_mem hzk m) w (hf.asymptotic _ _ hw)
  have hinv : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  have hfwd : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  refine ⟨n,le_trans (le_max_left _ _) hn, g.symm^[m] w, ⟨hu' ?_,hK.backward_mem hwk m⟩,hv' ?_⟩
  · have hnear := hj m hm _ _ hw'
    rw [hinv.iterate m] at hnear
    exact mem_ball.mpr hnear
  · have hn' := le_trans (le_max_right _ _) hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    have hnear := hk i (by omega) _ _ hw
    have he := mem_ball.mp hend
    rw [Nat.add_comm m i, iterate_add_apply] at he
    apply mem_ball.mpr
    rw [Nat.add_comm m i, iterate_add_apply, hfwd.iterate m]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hnear he).trans_eq (add_halves b))

variable [CompactSpace M] {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

theorem saturated (B : OrbitBrackets g S o incl) (hK : SaturatedCore g K)
    (x : M) (hx : x ∈ lateSet g K p) (y : M) (hy : Asymptotic g y x) :
    y ∈ lateSet g K p := by
  exact saturated_of_uniform B.uniformBrackets (fun _ hδ => B.core_decay hδ) hK x hx y hy

end lateSet

variable [CompactSpace M] {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- Minimality turns saturation of all late sets into relative backward visits. -/
theorem SaturatedCore.late_visits (hK : SaturatedCore g K)
    (hmin : ∀ L : Set M, SaturatedCore g L → L ⊆ K → K ⊆ L)
    (hs : ∀ p, ∀ x ∈ lateSet g K p, ∀ y, Asymptotic g y x → y ∈ lateSet g K p)
    (U W : Set M) (hu : IsOpen U) (hw : IsOpen W) (hu' : (U ∩ K).Nonempty)
    (hw' : (W ∩ K).Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ z ∈ U ∩ K, g.symm^[n] z ∈ W := by
  obtain ⟨p,hpu,hp⟩ := hu'
  obtain ⟨x,hxw,hx⟩ := hw'
  have hl : SaturatedCore g (lateSet g K p) :=
    ⟨lateSet.closed, lateSet.nonempty hK hp, lateSet.invariant hK, hs p⟩
  obtain ⟨n,hn,z,⟨hz,hzk⟩,he⟩ := hmin _ hl (lateSet.subset hK) hx W hw hxw U hu hpu N
  refine ⟨n,hn,_,⟨he,hK.forward_mem hzk n⟩,?_⟩
  rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n]

/-- Relative backward transitivity with an arbitrary waiting time. -/
theorem OrbitBrackets.late_visits (B : OrbitBrackets g S o incl) (hK : SaturatedCore g K)
    (hmin : ∀ L : Set M, SaturatedCore g L → L ⊆ K → K ⊆ L)
    (U W : Set M) (hu : IsOpen U) (hw : IsOpen W) (hu' : (U ∩ K).Nonempty)
    (hw' : (W ∩ K).Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ z ∈ U ∩ K, g.symm^[n] z ∈ W := by
  exact hK.late_visits hmin (fun _ => lateSet.saturated B hK) U W hu hw hu' hw' N

end OneSided
