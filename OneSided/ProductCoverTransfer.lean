module

public import OneSided.ProductCover

/-!
# Independence of the choice of metric universal cover

The local isometry property and minimizing segments make any change
of universal cover an isometry. Transport the bracket and the least
intrinsic speeds to see that Proposition 7.2 applies to any choice
of lifted metric and any lift of the dynamics satisfying these conditions.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {X Y M : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace M]

/-- Being locally an isometry, allowing the scale to vary. -/
def LocallyIsometric (p : X → M) : Prop :=
  ∀ x : X, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, dist (p a) (p b) = dist a b

theorem locally_path_of_segments (h : HasSegments X) : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
  intro x r hr
  refine ⟨x,mem_ball_self hr,?_⟩
  intro y hy
  obtain ⟨γ,hγ,h₀,h₁,H⟩ := h x y
  refine ⟨⟨⟨γ,hγ⟩,h₀,h₁⟩,fun t => ?_⟩
  have ht := H 0 t t.2.1
  rw [h₀] at ht
  apply mem_ball.mpr
  change dist (γ t) x < r
  rw [dist_comm]
  exact ht.trans_lt ((mul_le_of_le_one_right dist_nonneg
    ((sub_le_self _ (show (0 : ℝ) ≤ ((0 : I) : ℝ) from le_rfl)).trans t.2.2)).trans_lt
      ((dist_comm _ _).trans_lt (mem_ball.mp hy)))

theorem LocallyIsometric.transfer {p : X → M} {q : Y → M} {T : X → Y}
    (hp : LocallyIsometric p) (hq : LocallyIsometric q) (hs : HasSegments X)
    (hc : Continuous T) (he : ∀ a, q (T a) = p a) (x y : X) : dist (T x) (T y) ≤ dist x y := by
  let v (a : X) := dist (T a) (T y)
  have step (z : X) : ∃ s : Set X, IsOpen s ∧ z ∈ s ∧
      ∀ a ∈ s, ∀ b ∈ s, v a - v b ≤ (1 : ℝ) * dist a b := by
    obtain ⟨U,ho,hz,hU⟩ := hp z
    obtain ⟨V,hv,ht,hV⟩ := hq (T z)
    refine ⟨U ∩ T ⁻¹' V,ho.inter (hv.preimage hc),⟨hz,ht⟩,?_⟩
    intro a ha b hb
    rw [one_mul,← hU a ha.1 b hb.1,← he,← he, hV _ ha.2 _ hb.2]
    exact sub_le_iff_le_add.mpr (dist_triangle _ _ _)
  simpa only [v,dist_self,sub_zero,one_mul] using hs.global_bound zero_le_one step x y

theorem change_cover [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {p : X → M} {q : Y → M}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (ho : Surjective q)
    (hu : LocallyIsometric p) (hv : LocallyIsometric q)
    (hs : HasSegments X) (ht : HasSegments Y) :
    ∃ T : X ≃ᵢ Y, ∀ a, q (T a) = p a := by
  let _ := locally_path_of_segments hs
  let _ := locally_path_of_segments ht
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y,he⟩ := ho (p x)
  let P : C(X,M) := ⟨p,hp.continuous⟩
  let Q : C(Y,M) := ⟨q,hq.continuous⟩
  obtain ⟨a,⟨ha,hap⟩,-⟩ := hq.existsUnique_continuousMap_lifts P x y he
  obtain ⟨b,⟨hb,hbp⟩,-⟩ := hp.existsUnique_continuousMap_lifts Q y x he.symm
  change q ∘ a = p at hap
  change p ∘ b = q at hbp
  have hl : b ∘ a = id := hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
    (by rw [← comp_assoc,hbp,hap,comp_id]) x (by rw [comp_apply,ha,hb,id_eq])
  have hr : a ∘ b = id := hq.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
    (by rw [← comp_assoc,hap,hbp,comp_id]) y (by rw [comp_apply,hb,ha,id_eq])
  refine ⟨⟨⟨a,b,congrFun hl,congrFun hr⟩,Isometry.of_dist_eq ?_⟩,congrFun hap⟩
  intro s t
  have h' := hv.transfer hu ht b.continuous (congrFun hbp) (a s) (a t)
  have h₀ (u) : b (a u) = u := congrFun hl u
  rw [h₀,h₀] at h'
  exact le_antisymm (hu.transfer hv hs a.continuous (congrFun hap) _ _) h'

theorem speeds_image (T : X ≃ᵢ Y) (s : Set X) (x y : X) :
    speeds s x y ⊆ speeds (T '' s) (T x) (T y) := by
  rintro L ⟨γ,hγ,h₀,h₁,hs,h⟩
  exact ⟨T ∘ γ,T.continuous.comp hγ,congrArg T h₀,congrArg T h₁,
    fun _ => mem_image_of_mem T (hs _),
    fun _ _ => (T.dist_eq _ _).trans_le (h _ _)⟩

theorem intrinsic_image (T : X ≃ᵢ Y) (s : Set X) (x y : X) :
    intrinsic (T '' s) (T x) (T y) = intrinsic s x y := by
  have rev := speeds_image T.symm (T '' s) (T x) (T y)
  rw [image_image,show (fun x => T.symm (T x)) = id from funext T.symm_apply_apply,image_id,
    T.symm_apply_apply,T.symm_apply_apply] at rev
  exact congrArg sInf (Subset.antisymm rev (speeds_image T s x y))

theorem stable_image {F : X ≃ₜ X} {G : Y ≃ₜ Y} (T : X ≃ᵢ Y)
    (h : Semiconj T F G) (x : X) :
    T '' Dynamics.stableSet F x = Dynamics.stableSet G (T x) := by
  ext y
  obtain ⟨w,rfl⟩ := T.surjective y
  rw [T.injective.mem_set_image,mem_stableSet_iff_asymptotic,mem_stableSet_iff_asymptotic]
  simp only [Asymptotic,← h.iterate_right _ _,T.dist_eq]

theorem PolynomialGlobalProduct.transfer {F : X ≃ₜ X} {G : Y ≃ₜ Y}
    (H : PolynomialGlobalProduct F) (T : X ≃ᵢ Y) (h : Semiconj T F G) :
    PolynomialGlobalProduct G := by
  obtain ⟨b,C,q,hb,hC,hq,H⟩ := H
  have hi : Semiconj T F.symm G.symm := by
    intro u
    apply G.injective
    rw [← h,F.apply_symm_apply,G.apply_symm_apply]
  refine ⟨fun e w => T (b (T.symm e) (T.symm w)),C,q,T.continuous.comp (hb.comp
    ((T.symm.continuous.comp continuous_fst).prodMk (T.symm.continuous.comp continuous_snd))),
    hC,hq,?_⟩
  intro e w
  obtain ⟨x,rfl⟩ := T.surjective e
  obtain ⟨y,rfl⟩ := T.surjective w
  simp only [T.symm_apply_apply]
  rw [← stable_image T hi,← stable_image T h,
    ← image_inter T.injective,(H x y).1,image_singleton,intrinsic_image,intrinsic_image,T.dist_eq]
  exact ⟨rfl,(H x y).2⟩

/-- Transfer from the product construction to any other metric
universal cover on which locally the projection is an isometry. -/
theorem HasPolynomialCover.any_cover {f : M ≃ₜ M} (H : HasPolynomialCover f)
    [SimplyConnectedSpace X] {p : X → M} (hc : IsCoveringMap p)
    (ho : Surjective p) (hl : LocallyIsometric p) (hs : HasSegments X)
    {F : X ≃ₜ X} (hf : Semiconj p F f) : PolynomialGlobalProduct F := by
  obtain ⟨Y,d,q,_,hc',hsc,_,hs',⟨δ,hδ,Hδ⟩,_,H'⟩ := H
  have hl' : LocallyIsometric q :=
    fun y => ⟨ball y δ,isOpen_ball,mem_ball_self hδ,(Hδ y).1⟩
  obtain ⟨T,he⟩ := change_cover hc' hc ho hl' hl hs' hs
  let G := (T.toHomeomorph.trans F).trans T.symm.toHomeomorph
  have hg (y) : T (G y) = F (T y) := T.apply_symm_apply _
  apply PolynomialGlobalProduct.transfer _ T hg
  apply H'
  intro y
  rw [← he, hg,hf,he]

end OneSided.ProductCover
