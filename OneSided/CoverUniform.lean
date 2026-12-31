module

public import OneSided.AffineCover
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Uniform estimates in a cocompact group covering

All projection estimates use only compactness of representatives and local
injectivity. For inverse control we separate a compact annulus from the
diagonal. Equicontinuity on the stable subgroup follows by Baire category.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology Metric

namespace OneSided
section Baire

variable {S G : Type*} [Group S] [Group G] [TopologicalSpace S] [TopologicalSpace G]
    [IsTopologicalGroup S] [IsTopologicalGroup G] [RegularSpace G] [BaireSpace S]

/-- Pointwise contraction for a sequence of continuous homomorphisms gives
equicontinuity at the identity, without a choice of a linearizing norm. -/
theorem stable_equicontinuity (a : ℕ → S → G)
    (hm : ∀ n x y, a n (x * y) = a n x * a n y) (hc : ∀ n, Continuous (a n))
    (hs : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 1))
    {U : Set G} (hu : U ∈ 𝓝 1) : ∀ᶠ x in 𝓝 1, ∀ n, a n x ∈ U := by
  have hpair : ∀ᶠ z : G × G in 𝓝 (1,1), z.1⁻¹ * z.2 ∈ U := by
    have hh := (continuous_fst.inv.mul continuous_snd :
      Continuous (fun z : G × G => z.1⁻¹ * z.2)).continuousAt (x := (1,1))
    exact hh.preimage_mem_nhds (by change U ∈ 𝓝 ((1 : G)⁻¹ * 1); simpa using hu)
  rw [nhds_prod_eq] at hpair
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_prod_iff.mp hpair
  obtain ⟨K,hK,hclosed,hsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hP hQ)
  let F (k : ℕ) : Set S := ⋂ n ≥ k, a n ⁻¹' K
  have hf (k : ℕ) : IsClosed (F k) :=
    isClosed_iInter fun n => isClosed_iInter fun _ => hclosed.preimage (hc n)
  have hu' : ⋃ k, F k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((hs x).eventually hK)
    exact mem_iUnion.mpr ⟨k, mem_iInter₂.mpr hk⟩
  obtain ⟨k,y,hy⟩ := nonempty_interior_of_iUnion_of_closed hf hu'
  have ht : ∀ᶠ x in 𝓝 (1 : S), y * x ∈ F k := by
    apply (continuous_const.mul continuous_id : Continuous (fun x => y * x)).continuousAt.preimage_mem_nhds
    change F k ∈ 𝓝 (y * 1)
    simpa only [mul_one] using mem_interior_iff_mem_nhds.mp hy
  have hinit : ∀ᶠ x in 𝓝 (1 : S), ∀ n ∈ Iio k, a n x ∈ U := by
    apply (eventually_all_finite (finite_Iio k)).mpr
    intro n _
    have h1 : a n 1 = 1 := by
      apply mul_left_cancel (a := a n 1)
      rw [← hm,mul_one,mul_one]
    exact (hc n).continuousAt.preimage_mem_nhds (by rwa [h1])
  filter_upwards [ht,hinit] with x hx hi n
  by_cases hk : n < k
  · exact hi n hk
  have hy' : a n y ∈ K := mem_iInter₂.mp (show y ∈ F k from interior_subset hy) n (le_of_not_gt hk)
  have hx' : a n (y*x) ∈ K := mem_iInter₂.mp hx n (le_of_not_gt hk)
  have hp : (a n y)⁻¹ * a n (y*x) ∈ U :=
    hPQ (show (a n y, a n (y*x)) ∈ P ×ˢ Q from ⟨(hsub hy').1,(hsub hx').2⟩)
  rwa [hm,inv_mul_cancel_left] at hp

end Baire

namespace AffineCover
variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} (D : AffineCover f G Γ)

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [CompactSpace X] in
theorem p_shift {b : G} (hb : b ∈ D.lattice) (x : G) : D.p (b * x) = D.p x := by
  obtain ⟨g,hg,rfl⟩ := (D.mem_lattice b).mp hb
  rw [← D.translation g hg,D.p_act]

theorem left_reps : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ b ∈ D.lattice, ∃ u ∈ K, b * u = x := by
  obtain ⟨K,hK,hcov⟩ := D.cocompact
  refine ⟨Inv.inv '' K,hK.image continuous_inv,?_⟩
  intro x
  obtain ⟨u,hu,b,hb,he⟩ := hcov x⁻¹
  exact ⟨b⁻¹,D.lattice.inv_mem hb,u⁻¹,⟨u,hu,rfl⟩,
    by rw [← mul_inv_rev,he,inv_inv]⟩

theorem uniform_projection {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ x, dist (D.p (x * u)) (D.p x) < ε := by
  obtain ⟨K,hK,hcov⟩ := D.left_reps
  have h : ∀ᶠ u in 𝓝 (1 : G), ∀ k ∈ K, dist (D.p (k * u)) (D.p k) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro k _
    have hc : Continuous (fun z : G × G => dist (D.p (z.2 * z.1)) (D.p z.2)) :=
      (D.covering.continuous.comp (continuous_snd.mul continuous_fst)).dist
        (D.covering.continuous.comp continuous_snd)
    exact (hc.continuousAt (x := (1,k))).eventually_lt_const (by simpa)
  filter_upwards [h] with u hu x
  obtain ⟨b,hb,k,hk,rfl⟩ := hcov x
  rw [mul_assoc,D.p_shift hb,D.p_shift hb]
  exact hu _ hk

end AffineCover
end OneSided
