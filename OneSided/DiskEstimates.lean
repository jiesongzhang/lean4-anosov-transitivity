module

public import OneSided.SlideSlice
public import OneSided.IntrinsicLift
public import OneSided.MeasuredCharts

/-!
# From estimates on individual disks to first-contact transport

The data used here are independent of the path from a basin point to
the repeller. They concern only a disk contained in the basin, a map
whose unstable legs are short after j inverse steps, and subdisks lying
at a specified distance from the complement after k < j inverse steps.
-/

@[expose] public section
open Metric Set Function
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : M ≃ₜ M}
  {N d : ℕ} {D : ℕ → ℝ}

/-- Clearance is always measured in the actual pullback leaf. -/
noncomputable def forbiddenSet (A : PathAtlas g) (P : Repeller g) (y : M) :=
  (OrbitLeaf.pt : OrbitLeaf A y → M) ⁻¹' P.basinᶜ

/-- Local analytic requirements. There is no path, first-contact
radius, or admissibility predicate among the inputs. -/
structure DiskEstimates (C : Cocycle (⇑f) E) (A : PathAtlas (power f N))
    (U : PathAtlas (power f N).symm) (P : Repeller (power f N)) (G : Charts d D) where
  rectangle : LocalRectangle A U
  boxes : 1 + 1 / rectangle.stepSize ≤ G.A
  growth : U.H ≤ G.H
  jac : G.Distortion
  profile : IntrinsicProfile A C jac
  ε : ℝ
  pos : 0 < ε
  tail : G.tail ≤ A.window/2
  delta : ∀ n, Real.exp (jac.L / (1 - jac.q)) * G.δ n ≤ A.window/2
  patch : ∀ {y v : M} {r : ℝ} {j : ℕ} {F : OrbitLeaf A y → OrbitLeaf A v},
    0 < r → r < min 1 (G.ρ₀ / 2) →
    (∀ z ∈ closedBall (OrbitLeaf.center A y) r, z.pt ∈ P.basin) →
    DiskMap A U r j ε F →
    ∀ k < j, ∀ x ∈ closedBall (OrbitLeaf.center A y) r,
    G.ρ₀ ≤ infDist (OrbitLeaf.back A y k x) (OrbitLeaf.back A y k '' forbiddenSet A P y) →
    ∀ (n : ℕ) (u : ℝ), 0 < u →
    closedBall x u ⊆ closedBall (OrbitLeaf.center A y) r →
    MapsTo (OrbitLeaf.back A y k) (closedBall x u)
      (closedBall (OrbitLeaf.back A y k x) (Real.exp (jac.L / (1 - jac.q)) * G.δ n)) →
    Nonempty (G.PatchData n j k F x u)

namespace DiskEstimates

variable {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {C : Cocycle (⇑f) E} {P : Repeller (power f N)} {G : Charts d D}
  (D₀ : DiskEstimates C A U P G)

noncomputable def η : ℝ := min (min U.γ U.δ) (min (D₀.ε/U.C) (A.window/4))

theorem η_pos : 0 < D₀.η :=
  lt_min (lt_min U.radius_pos U.small_pos)
    (lt_min (div_pos D₀.pos U.C_pos) (div_pos A.window_pos (by norm_num)))

theorem η_le : 2 * D₀.η + A.window/2 ≤ A.window := by
  have h : D₀.η ≤ A.window/4 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [h]

variable [Nontrivial E] [FiniteDimensional ℝ E] {y p : M}
  {c : CenterArc U y p} {r T : ℝ} {h : SlideMap A y c.β}

/-- A short prefix gives the disk data by evaluating one slice. -/
theorem disk (hr : 0 < r) (hr' : r < min 1 (G.ρ₀ / 2))
    (hin : ∀ z ∈ closedBall (OrbitLeaf.center A y) r, z.pt ∈ P.basin)
    (Q : SlidePrefix A U y c.β r T h) {j : ℕ}
    (hs : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      dist ((power f N).symm^[j] z.pt) ((power f N).symm^[j] (h t z).pt) < D₀.η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Nonempty (D₀.jac.DiskData j (h t) (OrbitLeaf.center A y) r (forbiddenSet A P y)) := by
  have h₁ : D₀.η ≤ min U.γ U.δ := min_le_left _ _
  have h₂ : D₀.η ≤ D₀.ε / U.C := (min_le_right _ _).trans (min_le_left _ _)
  have hm := Q.diskMap (h₁.trans (min_le_left _ _)) (h₁.trans (min_le_right _ _))
    ((mul_comm _ _).trans_le ((le_div_iff₀ U.C_pos).mp h₂)) hs ht
  let J : D₀.jac.IntrinsicDisk A j (h t) (OrbitLeaf.center A y) r (forbiddenSet A P y) := {
    scale := A.window/2
    tail_le := D₀.tail
    delta_le := D₀.delta
    box := fun _ hsub hc _ hx hfit w hw =>
      (Q.terminal_box ht D₀.η_le (hs t ht) hsub hc hx hfit w hw).trans G.A_ge
    patch := D₀.patch hr hr' hin hm }
  exact ⟨J.toDisk D₀.profile⟩

/-- First-contact data are now sufficient. All path and extension fields
are constructed using the pair of atlases and the local rectangle. -/
noncomputable def transport (D₀ : DiskEstimates C A U P G) (I : CoreIntersections (power f N) A.γ)
    (c : CenterArc U y p) {R : ℝ} (hR : R < min 1 (G.ρ₀ / 2))
    (hin : ∀ z ∈ ball (OrbitLeaf.center A y) R, z.pt ∈ P.basin)
    (htouch : ∃ z : OrbitLeaf A y, dist z (OrbitLeaf.center A y) = R ∧ z.pt ∉ P.basin) :
    Transport P (A.plaques I) G y p R where
  touch := htouch
  interior := hin
  unit := (lt_min_iff.mp hR).1.le
  margin := (lt_min_iff.mp hR).2.le
  L := c.L
  length_nonneg := c.nonneg
  β := c.β
  start := c.start
  finish := c.finish
  θ := max A.θ U.θ
  ξ := D₀.rectangle.stepSize
  η := D₀.η
  pos := lt_of_lt_of_le (by
    by_contra! he
    exact (not_lt_of_ge A.product) ((mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans A.H_ge) he).trans_lt zero_lt_one)) (le_max_left _ _)
  lt := max_lt A.lt U.lt
  box_pos := D₀.rectangle.step_pos
  short_pos := D₀.η_pos
  jac := D₀.jac
  boxes := D₀.boxes
  valid := SlidePrefix A U y c.β
  initial := fun r _ => SlidePrefix.initial A U c.start r
  origin := fun _ _ _ Q => Q.origin
  center := fun _ _ _ Q => Q.center
  continuous := fun _ _ _ Q _ hz => Q.track hz
  bounded := fun _ _ _ Q => Q.stable
  extend := fun _ hr _ hT _ Q _ hfit _ hS hstep =>
    Q.extend D₀.rectangle (le_max_left _ _) D₀.growth hr.1.le hT.1 hS.1 hfit hstep
  trace := fun _ _ _ _ _ Q _ hfit j _ ht _ hz =>
    Q.boxTrace D₀.rectangle (le_max_left _ _) (le_max_right _ _) D₀.growth G.A_ge hfit j ht hz
  disks := fun _ hr _ _ _ Q _ hs _ ht =>
    D₀.disk hr.1 (hr.2.trans hR) (fun z hz => hin z ((mem_closedBall.mp hz).trans_lt hr.2)) Q hs ht

end DiskEstimates

end OneSided
