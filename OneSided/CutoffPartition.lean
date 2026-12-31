module

public import OneSided.CutoffBranch
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A finite, disjoint source partition for the cutoff

Each piece is encoded in a genuine source chart. Its closure stays in the
injectivity region, so the branch extends across every point in the closure
of the target image. The latter images need not be disjoint.
-/

@[expose] public section

open Metric Set Filter Topology Function MeasureTheory
open scoped NNReal ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y] {x : S} {r : ℝ} {f : S → Y}

/-- A space with minimizing segments has connected closed balls. -/
theorem HasSegments.preconnected (hs : HasSegments S) (x : S) (r : ℝ) :
    IsPreconnected (closedBall x r) := by
  have arc (z : S) (hz : z ∈ closedBall x r) :
      ∃ t ⊆ closedBall x r, x ∈ t ∧ z ∈ t ∧ IsPreconnected t := by
    obtain ⟨c,hc,h₀,h₁,h⟩ := hs x z
    refine ⟨range c, ?_, ⟨0,h₀⟩, ⟨1,h₁⟩, isPreconnected_range hc⟩
    rintro _ ⟨a,rfl⟩
    have ha := h 0 a (show (0 : unitInterval) ≤ a from a.2.1)
    change dist (c 0) (c a) ≤ dist x z * (a.val - 0) at ha
    rw [h₀, sub_zero] at ha
    exact mem_closedBall.mpr ((dist_comm _ _).trans_le (ha.trans
      ((mul_le_of_le_one_right dist_nonneg a.2.2).trans ((dist_comm _ _).trans_le hz))))
  apply isPreconnected_of_forall_pair
  intro z hz w hw
  obtain ⟨s,hs,hx,hz,hs'⟩ := arc z hz
  obtain ⟨t,ht,hx',hw,ht'⟩ := arc w hw
  exact ⟨s ∪ t, union_subset hs ht, Or.inl hz, Or.inr hw, hs'.union x hx hx' ht'⟩

namespace SmoothDisk

variable [MeasurableSpace S] [BorelSpace S]

/-- The chart takes only the selected Borel piece as its domain. -/
structure Cell (d : ℕ) (x : S) (r : ℝ) (f : S → Y) [MeasurableSpace S] where
  sheet : Sheet x r f
  domain : Set S
  meas : MeasurableSet domain
  inside : closure domain ⊆ sheet.U
  code : domain → Fin d → ℝ
  embed : MeasurableEmbedding code

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} (P : SmoothDisk d E x r f)

namespace Cell
variable (A : Cell d x r f)

/-- Return from chart coordinates to the actual source point. -/
noncomputable def point (z : range A.code) : S := (A.embed.equivRange.symm z).val

omit [BorelSpace S] in
theorem embedding : MeasurableEmbedding A.point :=
  (MeasurableEmbedding.subtype_coe A.meas).comp A.embed.equivRange.symm.measurableEmbedding

omit [BorelSpace S] in
theorem points : range A.point = A.domain := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact (A.embed.equivRange.symm v).property
  intro hu
  exact ⟨A.embed.equivRange ⟨u,hu⟩, by simp [point]⟩

omit [BorelSpace S] in
theorem mem (z : range A.code) : A.point z ∈ A.sheet.U :=
  A.inside (subset_closure (A.embed.equivRange.symm z).property)

omit [BorelSpace S] in
theorem sub : A.domain ⊆ closedBall x r :=
  fun _ hu => A.sheet.inside (A.inside (subset_closure hu))

omit [BorelSpace S] in
theorem image : range (f ∘ A.point) = f '' A.domain := by
  rw [Set.range_comp, A.points]

omit [BorelSpace S] in
theorem mass (σ : Measure S) : (σ.comap A.point) univ = σ A.domain := by
  rw [A.embedding.comap_apply, image_univ, A.points]

omit [BorelSpace S] in
theorem integral (σ : Measure S) (J : S → ℝ≥0∞) :
    (∫⁻ u in A.domain, J u ∂σ) = ∫⁻ z, J (A.point z) ∂σ.comap A.point := by
  conv_lhs => rw [← A.points, ← A.embedding.map_comap, A.embedding.lintegral_map]

include P in
omit [BorelSpace S] in
theorem extends_to [ProperSpace S] :
    closure (range (f ∘ A.point)) ⊆ f '' A.sheet.U := by
  rw [A.image]
  have hc := (isCompact_closedBall x r).closure_of_subset A.sub
  have sub : closure A.domain ⊆ closedBall x r := fun _ hu => A.sheet.inside (A.inside hu)
  exact (closure_minimal (image_mono subset_closure)
    (hc.image_of_continuousOn (P.cont.mono sub)).isClosed).trans (image_mono A.inside)

end Cell

variable [FiniteDimensional ℝ E] [ProperSpace S]

include P in
omit [MeasurableSpace S] [BorelSpace S] [ProperSpace S] in
private theorem local_cell {u : S} (hu : u ∈ ball x r) :
    ∃ (B : Sheet x r f) (a : ℝ), 0 < a ∧ closedBall u a ⊆ B.U ∧
      closedBall u a ⊆ (P.src u).target := by
  obtain ⟨e,V,ho,hv,he,hi,heq⟩ := P.local_inverse hu
  have ht : u ∈ (P.src u).target := by
    obtain ⟨hs,he⟩ := P.source u (ball_subset_closedBall hu)
    have h := (P.src u).map_source hs
    rwa [he] at h
  obtain ⟨a,ha,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.inter (P.src u).open_target).mem_nhds ⟨hv,ht⟩)
  exact ⟨⟨e,V,ho,he,hi,heq⟩,a,ha,fun _ h => (hsub h).1,fun _ h => (hsub h).2⟩

/-- Compactness chooses the sheets, then disjointification removes all
source overlaps without affecting the closure condition. -/
theorem partition :
    ∃ (n : ℕ) (A : Fin n → Cell d x r f),
      (closure {u | 0 < P.χ u} ⊆ ⋃ i, (A i).domain) ∧
      Pairwise (fun i j => Disjoint (A i).domain (A j).domain) := by
  classical
  let K := closure {u | 0 < P.χ u}
  have hc : IsCompact K := (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
    (P.support.trans ball_subset_closedBall)
  choose B a ha hb ht using fun u : K => P.local_cell (P.support u.property)
  let O := fun u : K => ball u.val (a u)
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover O (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u,hu⟩, mem_ball_self (ha _)⟩)
  let u (i : Fin I.card) : K := (I.equivFin.symm i).val
  let V (i : Fin I.card) := O (u i)
  let W := disjointed V
  have hW (i) : MeasurableSet (W i) := by
    rw [show W = disjointed V from rfl, disjointed_eq_inter_compl]
    exact measurableSet_ball.inter (MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  have hcl (i) : closure (W i) ⊆ closedBall (u i).val (a (u i)) :=
    (closure_mono (disjointed_le V i)).trans closure_ball_subset_closedBall
  let ψ (i) := P.frame.symm ∘ (P.src (u i).val).symm
  have emb (i) : MeasurableEmbedding ((W i).domRestrict (ψ i)) := by
    have hs : W i ⊆ (P.src (u i).val).target := (subset_closure.trans (hcl i)).trans (ht _)
    exact ContinuousOn.measurableEmbedding (hW i)
      (P.frame.symm.continuous.comp_continuousOn ((P.src _).continuousOn_symm.mono hs))
      (fun _ hx _ hy h => (P.src _).symm.injOn (hs hx) (hs hy) (P.frame.symm.injective h))
  refine ⟨I.card, fun i => ⟨B (u i),W i,hW i,(hcl i).trans (hb _),_,emb i⟩,
    ?_,disjoint_disjointed V⟩
  change K ⊆ ⋃ i, disjointed V i
  rw [iUnion_disjointed]
  intro z hz
  obtain ⟨w,hw,hm⟩ := mem_iUnion₂.mp (hI hz)
  refine mem_iUnion.mpr ⟨I.equivFin ⟨w,hw⟩,?_⟩
  simpa only [V,u,Equiv.symm_apply_apply] using hm

end SmoothDisk
end OneSided
