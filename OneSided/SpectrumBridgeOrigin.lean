module

public import OneSided.SpectrumBridgeAffineLift
public import OneSided.SpectrumBridgeOpenOrbit
public import OneSided.IntrinsicBoxes

/-!
# Finding the origin of the affine lift from expansivity

A fixed vector of the linear part would produce arbitrarily small
right translations commuting with the whole affine lift. After
projection the associated pairs of orbits remain close for every
integer time. Expansivity and local injectivity rule this out. The
twisted conjugacy argument then produces the unique fixed point.
-/

@[expose] public section

open Function Filter Topology Set Module
namespace OneSided.AffineLift

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    {X : Type} [MetricSpace X] {f : X ≃ₜ X} (D : AffineLift f G Γ)

/-- Lift the two orbits simultaneously. No fixed origin has been
chosen, and the projection is only a semiconjugacy. -/
theorem orbit_pair {u : G} (hu : D.L u = u) (n : ℤ) :
    ∃ x : G, D.p x = (f ^ n) (D.p 1) ∧ D.p (x*u) = (f ^ n) (D.p u) := by
  let T (x : G) := D.offset * D.L x
  have h : Semiconj D.p T f := D.intertwine
  have h' : Semiconj (fun x => D.p (x*u)) T f := by
    intro x
    change D.p (D.offset * D.L x * u) = f (D.p (x*u))
    rw [← D.intertwine,map_mul,hu,mul_assoc]
  have he (x : G) (m : ℕ) : D.p (T^[m] x) = (f ^ (m : ℤ)) (D.p x) := by
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate,h.iterate_right]
  have he' (x : G) (m : ℕ) : D.p (T^[m] x * u) = (f ^ (m : ℤ)) (D.p (x*u)) := by
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact h'.iterate_right m x
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · exact ⟨_,he 1 m,by simpa only [one_mul] using he' 1 m⟩
  · have hs : Surjective T := by
      intro y
      exact ⟨D.L.symm (D.offset⁻¹*y),by simp [T]⟩
    obtain ⟨x,hx⟩ := hs.iterate m 1
    refine ⟨x,(f ^ (m : ℤ)).injective ?_,(f ^ (m : ℤ)).injective ?_⟩
    · rw [← Dynamics.homeomorph_zpow_add_apply,add_neg_cancel,zpow_zero,
        Homeomorph.one_apply,← he,hx]
    · rw [← Dynamics.homeomorph_zpow_add_apply,add_neg_cancel,zpow_zero,
        Homeomorph.one_apply,← he',hx,one_mul]

variable [CompactSpace X] [IsTopologicalGroup G]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]
    (J : ExponentialChart G L) (hf : Dynamics.IsTwoSidedExpansive f)

include hf in
theorem no_fixed_vector (Y : L) (h : J.linear D.L Y = Y) : Y = 0 := by
  let e := J.log.trans (Module.finBasis ℝ L).equivFunL.toHomeomorph
  have : LocallyCompactSpace G := e.isOpenEmbedding.locallyCompactSpace
  let u (t : ℝ) := J.log.symm (t • Y)
  have hc : Continuous u := J.log.symm.continuous.comp
    (continuous_id.smul continuous_const)
  have h₀ : u 0 = 1 := by simp [u]
  have ht := hc.tendsto 0
  rw [h₀] at ht
  obtain ⟨c,hc,hex⟩ := hf
  obtain ⟨U,ho,h1,hi⟩ := D.covering.isLocalHomeomorph.isLocallyInjective 1
  obtain ⟨t,ht₀,htU,hsmall⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and
    ((ht.eventually ((ho.eventually_mem h1).and
      (D.space.uniform_projection hc))).filter_mono nhdsWithin_le_nhds)).exists
  have hu : D.L (u t) = u t := by
    unfold u
    rw [← J.exp_linear,map_smul,h]
  have he : D.p (u t) = D.p 1 := by
    apply hex
    intro n
    obtain ⟨x,hx,hxu⟩ := D.orbit_pair hu n
    rw [← hxu,← hx]
    exact (hsmall x).le
  have hz : J.log (u t) = 0 := (congrArg J.log (hi htU h1 he)).trans J.log_one
  rw [show J.log (u t) = t • Y from J.log.apply_symm_apply _] at hz
  exact (smul_eq_zero.mp hz).resolve_left ht₀

include J hf in
/-- The origin used in the model construction is forced by the
dynamics, without assuming a hyperbolic linear part. -/
theorem unique_fixed [LieModule.IsNilpotent L L] :
    ∃! x, D.offset * D.L x = x :=
  J.affine_fixed D.L (D.no_fixed_vector J hf) D.offset

end OneSided.AffineLift
