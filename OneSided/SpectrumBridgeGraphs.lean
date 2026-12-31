module

public import OneSided.SpectrumBridgeOrbit
public import OneSided.RotatedCriterion

/-!
# Realizing the lifted leaf on an intrinsic orbit leaf

Use the original one-step graph equations to differentiate the original
map on a leaf constructed for an arbitrary positive power. A Borel
rotation supplies measurable moving frames. It leaves every finite-time
distortion unchanged.
-/

@[expose] public section

open Function Set Metric Topology Filter
open scoped OneSided.OrbitLeaf
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
    {N : ℕ} {A : PathAtlas (power f N)} {x : M}

namespace StableModel

/-- The inverse coordinate formula and the graph equations suffice to
calculate the derivative. The map on the leaf is specified just by its
projection to the base. -/
theorem one_step (P : B.StableModel) (hN : 0 < N)
    {c : OrbitLeaf A x → OpenPartialHomeomorph E (OrbitLeaf A x)}
    (h₀ : ∀ z, 0 ∈ (c z).source) (hc : ∀ z, c z 0 = z)
    (ht : ∀ z q, q ∈ (c z).target → (c z).symm q = (P.coord z.pt q.pt).1)
    (F : OrbitLeaf A x ≃ₜ OrbitLeaf A x) (hp : Semiconj OrbitLeaf.pt F f)
    (z : OrbitLeaf A x) :
    HasStrictFDerivAt ((c (F z)).symm ∘ F ∘ c z) (B.stable z.pt).toContinuousLinearMap 0 := by
  have h := P.strict_restriction z.pt 1
  have he : segment f B.stable 1 z.pt = B.stable z.pt := by ext v; rfl
  rw [he] at h
  apply h.congr_of_eventuallyEq
  have hu := ((c z).continuousAt (h₀ z)).tendsto
  rw [hc] at hu
  have hv : F z ∈ (c (F z)).target := by
    have hb := (c (F z)).map_source (h₀ (F z))
    rwa [hc] at hb
  filter_upwards [hu.eventually (P.near hN z), P.travel_graph z.pt 1,
    (c z).open_source.mem_nhds (h₀ z),((F.continuous.tendsto z).comp hu).eventually
    ((c (F z)).open_target.eventually_mem hv)] with s hs hs' hz hF
  have hcoord : (P.coord z.pt (c z s).pt).1 = s :=
    (ht z _ ((c z).map_source hz)).symm.trans ((c z).left_inv hz)
  have hi := P.identify _ _ hs 1
  rw [hcoord] at hi
  rw [comp_apply] at hF
  rw [comp_apply,comp_apply,hs',hi,ht _ _ hF,hp,hp]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : B.StableModel}
    {J : M → M → E ≃ₗᵢ[ℝ] E} (R : P.FrameData)

include R in
/-- For every atlas for a power, the leaf above a fixed point carries
the data needed for the inverse-disk calculation. -/
theorem FrameData.lifted (D : B.Settings) (A : PathAtlas (power f N))
    (hN : 0 < N) (hx : f x = x) :
    ∃ H : SpectrumBridge.LiftedLeaf D.derivative (OrbitLeaf A x),
      H.p = OrbitLeaf.pt := by
  obtain ⟨F,K,q,hp,hK,hq,hq',hb⟩ := SpectrumBridge.orbit_map A hN hx D.lip D.inv
  obtain ⟨ρ,hρ,h⟩ := R.frames hN A
  obtain ⟨c,⟨U⟩,_,ht⟩ := h x
  let r := min ρ (1/16)
  have hr : 4 * r ≤ 4 * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  let U' : LeafFrames c r := { U with
    radius := lt_min hρ (by norm_num)
    source := fun z => (ball_subset_ball hr).trans (U.source z)
    target := fun z => (ball_subset_ball hr).trans (U.target z) }
  have h₀ (z) : 0 ∈ (c z).source := U.source z (mem_ball_self (by positivity))
  exact ⟨{
    F := F
    p := OrbitLeaf.pt
    projects := hp
    seg := OrbitLeaf.segments A x
    ρ := r
    small := min_le_right _ _
    c := c
    frames := U'
    derivative := P.one_step hN h₀ U.center ht F hp
    B := K
    bound := hK
    θ := q
    nonneg := hq
    lt := hq'
    contract := hb
  }, rfl⟩

end StableModel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)

include G in
/-- The cocycle realized on the lift has exactly the horizontal
finite-time distortion, including the supremum at time zero. -/
theorem HolderChords.lifted [Nonempty M] [MeasurableSpace E] [BorelSpace E]
    (hm : B.HorizontalMetric) (ht : B.StrictTransitions)
    (A : PathAtlas (power f N)) (hN : 0 < N) (hx : f x = x) :
    ∃ (C : Cocycle (⇑f) E) (H : SpectrumBridge.LiftedLeaf C (OrbitLeaf A x)),
      H.p = OrbitLeaf.pt ∧ ∀ n y, distortion (segment f C.step n y) =
        distortion (B.stableDerivative n y) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨O,hO⟩ := G.rotated_frames hm ht
  let G' := G.conjugate O
  let D := G'.settings (hm.conjugate O)
  let R := (hO (B.conjugate O).stable_model.some).some
  obtain ⟨H,hp⟩ := R.lifted D A hN hx
  refine ⟨D.derivative,H,hp,fun n y => ?_⟩
  change distortion (segment f (B.conjugate O).stable n y) = _
  rw [B.stableDerivative_eq,B.conjugate_segment O,FiberCocycle.inFrames_distortion]
  rfl

end OneSided.BlockCharts
