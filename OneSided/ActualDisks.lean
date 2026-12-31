module

public import OneSided.DiskEstimates
public import OneSided.VolumeCover

/-!
# The actual source and target of a rescaled disk

The source is the image of a compact intrinsic disk under a backward
iterate. As the point in the disk varies, the second endpoint describes
a continuous slide to a second stable leaf. Measurability of an ambient
representative follows from compactness and injectivity on the source.
-/

@[expose] public section

open Function Metric Set MeasureTheory Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

theorem Repeller.basin_back (P : Repeller g) (k : ℕ) {x : M} (hx : x ∈ P.basin) :
    g.symm^[k] x ∈ P.basin := by
  obtain ⟨n,hn⟩ := P.mem_basin.mp hx
  have h : g.symm^[n+k] x ∈ P.V := P.increasing (Nat.le_add_right n k) hn
  rw [iterate_add_apply] at h
  exact P.mem_basin.mpr ⟨n,h⟩

variable [CompactSpace M] {A : PathAtlas g} {U : PathAtlas g.symm} {P : Repeller g}
  {y v : M} {r ρ : ℝ}

/-- A lower bound for the distance to the pulled-back complement gives
an entire intrinsic ball inside the basin. -/
theorem clearance_disk {x : OrbitLeaf A y} {k : ℕ}
    (h : ρ ≤ infDist (OrbitLeaf.back A y k x) (OrbitLeaf.back A y k '' forbiddenSet A P y)) :
    A.disk (OrbitLeaf.back A y k x).pt ρ ⊆ P.basin := by
  intro w hw
  let z := OrbitLeaf.back A y k x
  let u : OrbitLeaf A (g.symm^[k] y) := ⟨w,A.trans z.stable hw.1⟩
  have hnear : dist z u < ρ := hw.2
  by_contra hn
  have hu : u ∈ OrbitLeaf.back A y k '' forbiddenSet A P y := by
    refine ⟨(OrbitLeaf.back A y k).symm u,?_,Homeomorph.apply_symm_apply _ _⟩
    intro hc
    have hb := P.basin_back k hc
    rw [OrbitLeaf.back_symm_pt, (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate k] at hb
    exact hn hb
  exact hnear.not_ge (h.trans (infDist_le_dist_of_mem hu))

/-- All indices are concrete restricted disk maps. The point x need
not be the center y of the original leaf. -/
structure ActualDisk (A : PathAtlas g) (U : PathAtlas g.symm) (P : Repeller g) (ρ : ℝ) where
  y : M
  v : M
  x : OrbitLeaf A y
  r : ℝ
  k : ℕ
  F : OrbitLeaf A y → OrbitLeaf A v
  cont : ContinuousOn F (closedBall x r)
  move : ∃ L, ∀ z ∈ closedBall x r, Reach g.symm U.θ L z.pt (F z).pt
  inside : A.disk (OrbitLeaf.back A y k x).pt ρ ⊆ P.basin

namespace ActualDisk

variable (a : ActualDisk A U P ρ)

noncomputable def src (z : OrbitLeaf A a.y) := OrbitLeaf.back A a.y a.k z
noncomputable def dst (z : OrbitLeaf A a.y) := OrbitLeaf.back A a.v a.k (a.F z)

noncomputable def source := (fun z => (a.src z).pt) '' closedBall a.x a.r
noncomputable def target := (fun z => (a.dst z).pt) '' closedBall a.x a.r
noncomputable def center := (a.src a.x).pt

noncomputable def patch : Patch where
  Y := OrbitLeaf A (g.symm^[a.k] a.v)
  core := a.dst '' closedBall a.x (a.r / 2)
  full := a.dst '' closedBall a.x a.r

theorem contract (z w : OrbitLeaf A a.y) : dist (a.F z) (a.F w) ≤ dist (a.dst z) (a.dst w) := by
  have h := OrbitLeaf.back_contract a.k (a.dst z) (a.dst w)
  refine le_trans ?_ (mul_le_of_le_one_left dist_nonneg (show A.θ ^ a.k ≤ 1 from
    pow_le_one₀ A.nonneg A.lt.le))
  simpa only [dst,Homeomorph.symm_apply_apply] using h

theorem cover {t : ℝ} (h : a.patch.covers t) : ∃ z, A.disk z t ⊆ a.target := by
  obtain ⟨q,hq⟩ := h
  change OrbitLeaf A (g.symm^[a.k] a.v) at q
  refine ⟨q.pt,fun w hw => ?_⟩
  let u : OrbitLeaf A (g.symm^[a.k] a.v) := ⟨w,A.trans q.stable hw.1⟩
  have hu : u ∈ ball q t := mem_ball.mpr ((dist_comm _ _).trans_lt hw.2)
  obtain ⟨z,hz,he⟩ := hq hu
  exact ⟨z,hz,congrArg OrbitLeaf.pt he⟩

theorem source_fit {t : ℝ} (h : ∀ z ∈ closedBall a.x a.r, dist (a.src z) (a.src a.x) < t) :
    a.source ⊆ A.disk a.center t := by
  rintro _ ⟨z,hz,rfl⟩
  have h' := (a.src a.x).reach_dist (a.src z)
  exact ⟨A.asymptotic h', (A.leafDist_le h').trans_lt ((dist_comm _ _).trans_lt (h z hz))⟩

theorem dst_cont : ContinuousOn a.dst (closedBall a.x a.r) :=
  (OrbitLeaf.back A a.v a.k).continuous.comp_continuousOn a.cont

private theorem maps_disk {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {o : M} {f : X → OrbitLeaf A o} (hf : ContinuousOn f s) :
    ∃ R, MapsTo (fun x => (f x).pt) s (A.disk o R) := by
  obtain ⟨L,hL⟩ := hs.bddAbove_image ((continuous_id.dist (continuous_const (y := OrbitLeaf.center A o))).comp_continuousOn hf)
  refine ⟨L+1,fun z hz => ⟨(f z).stable,?_⟩⟩
  have hd : dist (f z) (OrbitLeaf.center A o) ≤ L := hL ⟨z,hz,rfl⟩
  exact (dist_comm (OrbitLeaf.center A o) (f z)).trans_lt (hd.trans_lt (lt_add_one _))

variable [MeasurableSpace M] [BorelSpace M]

private theorem representative {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f τ : X → M} (hf : ContinuousOn f s)
    (hτ : ContinuousOn τ s) (hi : Injective f) :
    ∃ F : M → M, Measurable F ∧ ∀ z ∈ s, F (f z) = τ z := by
  classical
  let F := Function.extend f τ id
  have he (z : X) : F (f z) = τ z := hi.extend_apply τ id z
  let R := f '' s
  have hc : IsCompact R := hs.image_of_continuousOn hf
  have hF : ContinuousOn F R := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_of_isClosed_graph
    let e (q : R × M) := (q.1.val,q.2)
    have hg : (R.domRestrict F).graph = e ⁻¹' ((fun z => (f z, τ z)) '' s) := by
      ext q
      change F q.1.val = q.2 ↔ ∃ z ∈ s, (f z, τ z) = (q.1.val,q.2)
      constructor
      · intro hq
        obtain ⟨z,hz,hz'⟩ := q.1.property
        exact ⟨z,hz,Prod.ext hz' ((he z).symm.trans ((congrArg F hz').trans hq))⟩
      · rintro ⟨z,_,hz⟩
        rw [← (Prod.mk.inj hz).1, he, (Prod.mk.inj hz).2]
    rw [hg]
    exact (hs.image_of_continuousOn (hf.prodMk hτ)).isClosed.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨R.piecewise F id, ?_,fun z hz => ?_⟩
  · exact hF.measurable_piecewise continuous_id.continuousOn hc.measurableSet
  · rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem f hz), he]

/-- Each chosen source and target is realized by a single bounded
measurable slide. Its pullback Jacobian is handled by LocalHolonomy. -/
theorem slide : DiskSlide A U a.source a.target := by
  let s := closedBall a.x a.r
  have hs : IsCompact s := isCompact_closedBall _ _
  have hf : Continuous a.src := (OrbitLeaf.back A a.y a.k).continuous
  have hi : Injective (fun z => (a.src z).pt) :=
    fun _ _ he => (OrbitLeaf.back A a.y a.k).injective (OrbitLeaf.ext he)
  obtain ⟨F,hF,he⟩ := representative hs (OrbitLeaf.continuous_pt.comp hf).continuousOn
    (OrbitLeaf.continuous_pt.comp_continuousOn a.dst_cont) hi
  obtain ⟨R,hR⟩ := a.move
  obtain ⟨R₁,h₁⟩ := maps_disk hs hf.continuousOn
  obtain ⟨R₂,h₂⟩ := maps_disk hs a.dst_cont
  refine ⟨F,R,⟨(hs.image (OrbitLeaf.continuous_pt.comp hf)).measurableSet,hF,
    ⟨_,R₁,h₁.image_subset⟩,⟨g.symm^[a.k] a.v,R₂,?_⟩,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [show F (a.src z).pt = (a.dst z).pt from he z hz]
    exact h₂ hz
  · rintro _ ⟨z,hz,rfl⟩
    rw [show F (a.src z).pt = (a.dst z).pt from he z hz]
    apply (U.reach_iff _ _ _).mp
    change Reach g.symm U.θ R (a.src z).pt (a.dst z).pt
    rw [src,dst,OrbitLeaf.back_pt,OrbitLeaf.back_pt]
    exact U.push_le a.k (hR z hz)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,he z hz⟩

def Small (n : ℕ) (a : ActualDisk A U P ρ) : Prop :=
  a.source ⊆ A.disk a.center (1 / ((n : ℝ) + 1))

omit [MeasurableSpace M] [BorelSpace M] in
theorem source_scale (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ a : ActualDisk A U P ρ, Small n a → a.source ⊆ A.disk a.center δ := by
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).exists
  exact ⟨n,fun a ha => ha.trans (A.disk_mono a.center hn.le)⟩

noncomputable def family (hs : Dynamics.HasTwoSidedShadowing g) (hρ : 0 < ρ)
    {t : ℝ} (ht : 0 < t) : DiskFamily A U P (Small (A := A) (U := U) (P := P) (ρ := ρ)) (fun a => a.patch.covers t) where
  source a := a.source
  target a := a.target
  center a := a.center
  ρ := t
  ρ_pos := ht
  covered a := a.cover
  original a := a.slide
  source_scale := source_scale
  centers := P.centers_subset A U hs hρ fun a => a.inside

end ActualDisk
end OneSided
