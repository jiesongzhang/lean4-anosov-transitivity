module

public import OneSided.AffineCover
public import OneSided.BlockPowers

/-!
# Identifying the two stable sets without differentiating the conjugacy

At the image of the identity a single local inverse suffices. The
forward orbit of any asymptotic point eventually lies in the domain
of this inverse. Consecutive local lifts then agree with the dynamics
by local injectivity, giving a lift of the entire stable orbit.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Set Metric
namespace OneSided

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    {X : Type} [MetricSpace X] {f : X ≃ₜ X}

/-- A group embedding whose image consists exactly of the points
contracted to the identity. No leafwise projection estimates are assumed. -/
structure ModelStable (L : G ≃ₜ* G) (S : Type*) [Group S] [TopologicalSpace S] where
  incl : S →* G
  embedding : IsEmbedding incl
  stable : ∀ x : G, x ∈ range incl ↔ Tendsto (fun n : ℕ => L^[n] x) atTop (𝓝 1)

namespace AffineCover
variable (D : AffineCover f G Γ)

theorem project_iterate (k : ℕ) (x : G) : D.p (D.L^[k] x) = f^[k] (D.p x) :=
  (show Semiconj D.p D.L f from D.intertwine).iterate_right k x

theorem fixed (k : ℕ) : f^[k] (D.p 1) = D.p 1 := by
  rw [← D.project_iterate,iterate_map_one]

theorem stable_iff (y : X) :
    Asymptotic f y (D.p 1) ↔ Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 (D.p 1)) := by
  simp only [Asymptotic,D.fixed]
  exact tendsto_iff_dist_tendsto_zero.symm

theorem stable_inj {u v : G} (hu : Tendsto (fun n : ℕ => D.L^[n] u) atTop (𝓝 1))
    (hv : Tendsto (fun n : ℕ => D.L^[n] v) atTop (𝓝 1)) (he : D.p u = D.p v) : u = v := by
  obtain ⟨U,ho,h1,hin⟩ := D.covering.isLocalHomeomorph.isLocallyInjective 1
  obtain ⟨k,hk,hk'⟩ := ((hu.eventually (ho.eventually_mem h1)).and
    (hv.eventually (ho.eventually_mem h1))).exists
  apply D.L.injective.iterate k
  exact hin hk hk' (by rw [D.project_iterate,D.project_iterate,he])

/-- Construct a contracting lift by pulling back a sufficiently late
iterate of the local section at the identity. -/
theorem stable_surj (y : X) (hy : Asymptotic f y (D.p 1)) :
    ∃ v : G, D.p v = y ∧ Tendsto (fun n : ℕ => D.L^[n] v) atTop (𝓝 1) := by
  obtain ⟨e,h1,he⟩ := D.covering.isLocalHomeomorph 1
  have ht := (D.stable_iff y).mp hy
  have h1' : D.p 1 ∈ e.target := by rw [he]; exact e.map_source h1
  let u (n : ℕ) := e.symm (f^[n] y)
  have hu : Tendsto u atTop (𝓝 1) := by
    have h := (e.symm.continuousAt h1').tendsto.comp ht
    rw [show e.symm (D.p 1) = 1 by rw [he,e.left_inv h1]] at h
    exact h
  have hp : ∀ᶠ n in atTop, D.p (u n) = f^[n] y := by
    filter_upwards [ht.eventually (e.open_target.eventually_mem h1')] with n hn
    rw [he]
    exact e.right_inv hn
  have hlu : Tendsto (fun n => D.L (u n)) atTop (𝓝 1) := by
    have hh : Continuous (⇑D.L) := D.L.toHomeomorph.continuous
    change Tendsto (⇑D.L ∘ u) atTop (𝓝 1)
    simpa only [map_one] using hh.continuousAt.tendsto.comp hu
  have hfollow : ∀ᶠ n in atTop, D.L (u n) = u (n + 1) := by
    have hn := e.open_source.eventually_mem h1
    filter_upwards [hlu.eventually hn, (hu.comp (tendsto_add_atTop_nat 1)).eventually hn,
      hp,(tendsto_add_atTop_nat 1).eventually hp] with n ha hb hc hd
    apply e.injOn ha hb
    change e (D.L (u n)) = e (u (n+1))
    rw [← he,D.intertwine,hc,hd,iterate_succ_apply']
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.and hfollow)
  obtain ⟨v,hv⟩ := D.L.surjective.iterate k (u k)
  have htrace (n : ℕ) : D.L^[n+k] v = u (n+k) := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [Nat.succ_add,iterate_succ_apply',ih]
      exact (hk (n+k) (Nat.le_add_left _ _)).2
  refine ⟨v,f.injective.iterate k ?_,(tendsto_add_atTop_iff_nat k).mp ?_⟩
  · rw [← D.project_iterate,hv]
    exact (hk k le_rfl).1
  · exact (hu.comp (tendsto_add_atTop_nat k)).congr (fun n => (htrace n).symm)

variable [CompactSpace X] {N : ℕ} (hN : 0 < N) (A : PathAtlas (power f N))
  {S : Type*} [Group S] [TopologicalSpace S] (I : ModelStable D.L S)

omit [CompactSpace X] in
theorem incl_stable (s : S) : Tendsto (fun n : ℕ => D.L^[n] (I.incl s)) atTop (𝓝 1) :=
  (I.stable _).mp ⟨s,rfl⟩

/-- Project from the stable subgroup into the intrinsic orbit leaf. -/
def fromStable (hN : 0 < N) (s : S) : OrbitLeaf A (D.p 1) :=
  ⟨D.p (I.incl s), (asymptotic_power_iff f hN _ _).mpr ((D.stable_iff _).mpr <| by
    simp_rw [← D.project_iterate]
    exact D.covering.continuous.continuousAt.tendsto.comp (D.incl_stable I s))⟩

theorem fromStable_bijective : Bijective (D.fromStable A I hN) := by
  constructor
  · intro s t he
    exact I.embedding.injective (D.stable_inj (D.incl_stable I s)
      (D.incl_stable I t) (congrArg OrbitLeaf.pt he))
  · intro w
    obtain ⟨v,hv,hy⟩ := D.stable_surj w.pt ((asymptotic_power_iff f hN _ _).mp w.stable)
    obtain ⟨s,rfl⟩ := (I.stable v).mpr hy
    exact ⟨s, OrbitLeaf.ext hv⟩

end AffineCover
end OneSided
