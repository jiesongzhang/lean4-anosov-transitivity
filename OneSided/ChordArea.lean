module

public import OneSided.HolonomySlopes
public import OneSided.LeafDifferential

/-!
# From centered chord estimates to Hausdorff area

A comparison of stable chords only uses a quadrilateral with two short
unstable sides. The second vertex pair varies in an arbitrary neighborhood
of the first. The bracket supplies the two stable core conditions and
short unstable legs automatically on sufficiently close pairs.
-/

@[expose] public section

open Filter Function Metric Set Topology
namespace OneSided

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] {g : M ≃ₜ M}

/-- A pointwise upper comparison of stable coordinates at the ends
of a short unstable leg. The second leg is tested only nearby. -/
def ChordControl (U : PathAtlas g.symm) (v : M → M → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ x y, Reach g.symm U.θ δ x y →
    ∀ᶠ p : M × M in 𝓝 (x,y),
      p.1 ∈ orbitCore g ρ x → p.2 ∈ orbitCore g ρ y →
      Reach g.symm U.θ δ p.1 p.2 → x ≠ p.1 → ‖v y p.2‖ ≤ (1+ε) * ‖v x p.1‖

variable [CompactSpace M] {A : PathAtlas g} {U : PathAtlas g.symm}
  {x y : M} {z : OrbitLeaf A x}

open OrbitLeaf

theorem OrbitLeaf.eventually_core (z : OrbitLeaf A x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 z, p.pt ∈ orbitCore g ρ z.pt := by
  filter_upwards [ball_mem_nhds z hρ] with p hp
  exact fun n => ((p.reach_dist z).estimate n).trans
    ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans (mem_ball.mp hp).le)

theorem LocalRectangle.eventually_short (B : LocalRectangle A U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε →
      B.meet y z.pt ∈ U.disk z.pt r →
      ∀ᶠ p in 𝓝 z, Reach g.symm U.θ δ p.pt (B.lift y p).pt := by
  obtain ⟨η,hη,hh⟩ := U.short_of_bounded B.r hδ
  refine ⟨η,hη,fun x y z hz hu => ?_⟩
  have ht : dist z.pt (B.lift y z).pt < η := by
    rw [B.lift_pt hz.le]
    exact (U.ambient_dist _ _ hu.1).trans_lt hu.2
  filter_upwards [(continuous_const.dist continuous_pt).continuousAt.eventually_lt_const hz,
    (continuous_pt.continuousAt.dist
      (continuous_pt.continuousAt.comp (B.lift_continuousAt hz))).eventually_lt_const ht]
      with p hp hq
  have hb : Reach g.symm U.θ B.r p.pt (B.lift y p).pt := by
    rw [B.lift_pt hp.le]
    exact (B.spec _ _ hp.le).2
  have h := hh _ _ hb hq
  exact (U.reach_iff _ _ _).mpr ⟨h.1,h.2.le⟩

theorem ChordControl.shortSlopes {v : M → M → E} (h : ChordControl U v)
    (B : LocalRectangle A U)
    (hv : ∀ x (z : OrbitLeaf A x) (ε : ℝ), 0 < ε → ∀ᶠ p in 𝓝 z,
      dist z.pt p.pt ≤ (1+ε) * ‖v z.pt p.pt‖ ∧
      ‖v z.pt p.pt‖ ≤ (1+ε) * dist z.pt p.pt) : B.ShortSlopes := by
  intro ε hε
  have ht : Tendsto (fun t : ℝ => (1+t)^3) (𝓝[>] 0) (𝓝 1) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hu.const_add 1).pow 3
  obtain ⟨e,he,he'⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (lt_add_of_pos_right 1 hε))).exists
  have he₀ : 0 < e := he
  obtain ⟨δ,ρ,hδ,hρ,hch⟩ := h e he
  obtain ⟨r,hr,hshort⟩ := B.eventually_short hδ
  refine ⟨min r δ,lt_min hr hδ,fun x y z hz hu => ?_⟩
  have hxy : Reach g.symm U.θ δ z.pt (B.lift y z).pt := by
    rw [B.lift_pt hz.le]
    exact (U.reach_iff _ _ _).mpr ⟨hu.1,hu.2.le.trans (min_le_right _ _)⟩
  have hc := B.lift_continuousAt hz
  have hp := continuous_pt.continuousAt.prodMk_nhds
    (continuous_pt.continuousAt.comp hc)
  filter_upwards [hp.eventually (hch _ _ hxy),hshort x y z hz (U.disk_mono _ (min_le_left _ _) hu),
    z.eventually_core hρ,hc.tendsto.eventually ((B.lift y z).eventually_core hρ),
    hv x z e he,hc.tendsto.eventually (hv y (B.lift y z) e he),
    (continuous_const.dist continuous_pt).continuousAt.eventually_lt_const hz]
    with p hcomp hleg hs hs' hv₁ hv₂ hy
  by_cases heq : z.pt = p.pt
  · rw [heq,dist_self,dist_self,mul_zero]
  have hpos : 0 ≤ 1 + e := by positivity
  rw [← B.lift_pt hz.le,← B.lift_pt hy.le]
  apply hv₂.1.trans
  have heq := hcomp hs hs' hleg heq
  apply (mul_le_mul_of_nonneg_left (heq.trans (mul_le_mul_of_nonneg_left hv₁.2 hpos)) hpos).trans
  rw [← mul_assoc,← mul_assoc,← pow_two,← pow_succ]
  exact mul_le_mul_of_nonneg_right he'.le dist_nonneg

variable [NormedSpace ℝ E] {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
  {A' : PathAtlas (power f N)} {U' : PathAtlas (power f N).symm}

theorem LeafDifferential.normalized_chord (D : LeafDifferential A' C) (x)
    (z : OrbitLeaf A' x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 z,
      dist z.pt p.pt ≤ (1+ε) * ‖D.coord z.pt p.pt - D.coord z.pt z.pt‖ ∧
      ‖D.coord z.pt p.pt - D.coord z.pt z.pt‖ ≤ (1+ε) * dist z.pt p.pt := by
  have ht : Tendsto (fun p => (z,p)) (𝓝 z) (𝓝 (z,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (D.normalized x z (1+ε) (lt_add_of_pos_right 1 hε))]
    with p hp
  rw [← dist_eq_norm,dist_comm (D.coord _ _)]
  exact hp

theorem LeafDifferential.shortSlopes (D : LeafDifferential A' C)
    (B : LocalRectangle A' U')
    (h : ChordControl U' (fun x z => D.coord x z - D.coord x x)) :
    B.ShortSlopes :=
  h.shortSlopes B D.normalized_chord

end OneSided
