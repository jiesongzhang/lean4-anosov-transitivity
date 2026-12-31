module

public import OneSided.DiskScales

/-!
# Rescaled subdisks that occur in the proof

The time-j pullbacks are short in the unstable direction. At time k
the original subdisk lies in the prescribed small source ball, with
positive clearance to the complement of the inverse basin. These are
the only disks that need smooth estimates.
-/

@[expose] public section
open Function Metric Set
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {C : Cocycle (⇑f) E} {S : DiskScales C A U} {P : Repeller (power f N)}

/-- A single map and two times. The configuration is independent
of any candidate repeller or its inverse basin. -/
structure RescaledPatch (S : DiskScales C A U) where
  y : M
  v : M
  r : ℝ
  j : ℕ
  F : OrbitLeaf A y → OrbitLeaf A v
  pos : 0 < r
  small : r < min 1 (S.margin / 2)
  map : DiskMap A U r j S.ε F
  k : ℕ
  lt : k < j
  x : OrbitLeaf A y
  mem : x ∈ closedBall (OrbitLeaf.center A y) r
  n : ℕ
  u : ℝ
  radius : 0 < u
  sub : closedBall x u ⊆ closedBall (OrbitLeaf.center A y) r
  fit : MapsTo (OrbitLeaf.back A y k) (closedBall x u)
    (closedBall (OrbitLeaf.back A y k x) (S.factor * S.δ n))

namespace RescaledPatch

variable (a : RescaledPatch S)

/-- The target map at time -k, before any change of the center label. -/
noncomputable def out (z : OrbitLeaf A a.y) := OrbitLeaf.back A a.v a.k (a.F z)

/-- Clearance is used only when selecting an index for the volume argument. -/
def Clear (P : Repeller (power f N)) : Prop :=
  S.margin ≤ infDist (OrbitLeaf.back A a.y a.k a.x)
    (OrbitLeaf.back A a.y a.k '' forbiddenSet A P a.y)


/-- The actual disk index encodes the same map at time k. -/
noncomputable def index (hgap : a.Clear P) : ActualDisk A U P S.margin where
  y := a.y
  v := a.v
  x := a.x
  r := a.u
  k := a.k
  F := a.F
  cont := a.map.continuous.mono a.sub
  move := by
    refine ⟨U.H^a.j * S.ε,fun z hz => ?_⟩
    have hh := U.pull_reach a.j (a.map.legs z (a.sub hz))
    have he := (show LeftInverse (⇑(power f N)) (⇑(power f N).symm) from
      (power f N).right_inv).iterate a.j
    change Reach _ _ _ ((⇑(power f N))^[a.j] _) ((⇑(power f N))^[a.j] _) at hh
    rwa [he,he] at hh
  inside := clearance_disk hgap

theorem source_small (hgap : a.Clear P) : ActualDisk.Small a.n (a.index hgap) :=
  (a.index hgap).source_fit fun _ hz => (mem_closedBall.mp (a.fit hz)).trans_lt (S.δ_width a.n)

/-- The two forward products begin at different j-th preimages. -/
def sourceBlock (z : OrbitLeaf A a.y) : E ≃L[ℝ] E :=
  C.block N a.j ((power f N).symm^[a.j] z.pt)

def targetBlock (z : OrbitLeaf A a.y) : E ≃L[ℝ] E :=
  C.block N (a.j-a.k) ((power f N).symm^[a.j] (a.F z).pt)

/-- The derivative in the two charts at time -j. -/
def atShortLeg (z : OrbitLeaf A a.y) (T : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  (a.sourceBlock z).trans (T.trans (a.targetBlock z).symm)

theorem long_bounds (z : OrbitLeaf A a.y) :
    distortion (a.sourceBlock z).symm ≤ C.envelope (N*a.j) ∧
    distortion (a.targetBlock z) ≤ C.envelope (N*a.j) ∧
    ‖(a.sourceBlock z).toContinuousLinearMap‖ ≤ S.H ^ a.j ∧
    ‖(a.targetBlock z).symm.toContinuousLinearMap‖ ≤ S.H ^ (a.j - a.k) := by
  have h : S.frames.ceiling N ≤ S.H := (le_max_left _ _).trans (le_max_left _ _)
  have he : distortion (a.sourceBlock z).symm = distortion (a.sourceBlock z) := mul_comm _ _
  rw [he]
  exact ⟨C.dist_le_envelope _ le_rfl,
    C.dist_le_envelope _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),
    (S.frames.block_norms h a.j _).1,(S.frames.block_norms h (a.j-a.k) _).2⟩

end RescaledPatch
end OneSided
