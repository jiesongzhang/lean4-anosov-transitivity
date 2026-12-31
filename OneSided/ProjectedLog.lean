module

public import OneSided.AnosovSplitting
public import OneSided.FrameCriterion

/-!
# Horizontal estimates from projected logarithms

A logarithm expressed in adapted frames has horizontal component equal
to its projection along the unstable subspace. Compare these projections
in a local orthonormal frame. The two changes of basis determine a single
isometry for every common endpoint of a pair of small charts.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology Metric Set

namespace OneSided

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {F : FrameAtlas M T E V}
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {log : ∀ x : M, M → TangentSpace I x}

/-- The target is the subspace itself. No orthogonality between the
two summands is needed. -/
noncomputable def AnosovSplitting.proj (A : AnosovSplitting I f S U) (x : M) :
    TangentSpace I x →ₗ[ℝ] S x := (S x).projectionOnto (U x) (A.split x)

/-- Different orthonormal frames, constants and exponents may be used on
different neighborhoods. Values of the frames away from each neighborhood
are immaterial. -/
def AnosovSplitting.ProjectedLog (A : AnosovSplitting I f S U)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (log : ∀ x : M, M → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ (e : ∀ y : M, S y ≃ₗᵢ[ℝ] E) (K α : ℝ), 0 ≤ K ∧ 0 < α ∧
    ∀ᶠ t : M × M × M in 𝓝 (x,x,x),
      dist (e t.2.1 (A.proj t.2.1 (log t.2.1 t.2.2))) (e t.1 (A.proj t.1 (log t.1 t.2.2))) ≤
        K * dist t.1 t.2.1 ^ α

namespace FrameAtlas

/-- On the given ball, different lifts of a frame center use a common
tangent vector for the same endpoint. -/
def CommonLog (F : FrameAtlas M T E V) (I : ModelWithCorners ℝ W H)
    (log : ∀ x : M, M → TangentSpace I x) : Prop :=
  ∀ p y, dist y (F.π p) < F.d → F.frame I p (F.χ p y) = log (F.π p) y

/-- The horizontal axis of an adapted chart parametrizes the actual
stable subspace isometrically. -/
noncomputable def Adapted.stableFrame (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    (p : T) : E ≃ₗᵢ[ℝ] S (F.π p) := by
  let L : E →ₗᵢ[ℝ] S (F.π p) :=
    { toFun := fun u => ⟨F.frame I p (u,0),(adapt.horizontal p _).mpr rfl⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change F.frame I p (u+v,0) = F.frame I p (u,0) + F.frame I p (v,0)
        rw [show (u+v,(0 : V)) = (u,0) + (v,0) by simp]
        unfold frame
        erw [map_add,map_add]
      map_smul' := by
        intro c u
        apply Subtype.ext
        change F.frame I p (c • u,0) = c • F.frame I p (u,0)
        rw [show (c • u,(0 : V)) = c • (u,0) by simp]
        unfold frame
        erw [map_smul,map_smul]
      norm_map' := adapt.normS p }
  refine LinearIsometryEquiv.ofSurjective L ?_
  intro v
  have hs : Surjective (F.frame I p) :=
    ((smooth.center p).mfderivToContinuousLinearEquiv one_ne_zero).surjective
  obtain ⟨⟨u,w⟩,hw⟩ := hs v.val
  have h : w = 0 := (adapt.horizontal p (u,w)).mp (hw.symm ▸ v.property)
  subst w
  exact ⟨u,Subtype.ext hw⟩

theorem Adapted.proj_frame (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    (A : AnosovSplitting I f S U) (p : T) (z : E × V) :
    A.proj (F.π p) (F.frame I p z) = adapt.stableFrame smooth p z.1 := by
  have he : F.frame I p z = F.frame I p (z.1,0) + F.frame I p (0,z.2) := by
    conv_lhs => rw [show z = (z.1,0) + (0,z.2) by simp]
    unfold frame
    erw [map_add,map_add]
  erw [he,map_add,Submodule.projectionOnto_apply_right (A.split (F.π p))
    ⟨_,(adapt.vertical p (0,z.2)).mpr rfl⟩,add_zero]
  exact Submodule.projectionOnto_apply_left (A.split (F.π p)) (adapt.stableFrame smooth p z.1)

theorem CommonLog.proj_eq (hlog : F.CommonLog I log) (A : AnosovSplitting I f S U)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    {p : T} {x : M} (hx : dist x (F.π p) < F.d) :
    A.proj (F.π p) (log (F.π p) x) = adapt.stableFrame smooth p (F.χ p x).1 := by
  rw [← hlog p x hx,adapt.proj_frame smooth A]

end FrameAtlas

namespace AnosovSplitting

private theorem holder_mono {d a b p q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) (hqp : q ≤ p) :
    a * d ^ p ≤ b * d ^ q :=
  mul_le_mul hab (Real.rpow_le_rpow_of_exponent_ge' hd hd' hq.le hqp)
    (Real.rpow_nonneg hd _) (ha.trans hab)

/-- A witness is chosen once per ball, so it still works for every
point in that ball after making the scale uniform. -/
private theorem compact_holder {X C : Type} [MetricSpace X] {s : Set X} (hs : IsCompact s)
    (P : X → Prop) (u : C → X → ℝ) (v : X → ℝ)
    (hc : Continuous v) (hn : ∀ y, 0 ≤ v y) (hz : ∀ x ∈ s, v x = 0)
    (h : ∀ x ∈ s, ∃ (c : C) (K α : ℝ), 0 ≤ K ∧ 0 < α ∧
      ∀ᶠ y in 𝓝 x, P y → u c y ≤ K * v y ^ α) :
    ∃ r K α : ℝ, 0 < r ∧ 0 ≤ K ∧ 0 < α ∧ ∀ x ∈ s, ∃ c, ∀ y, dist y x < r →
      P y → u c y ≤ K * v y ^ α := by
  let J := Ioi (0 : ℝ) × Ici (0 : ℝ) × Ioi (0 : ℝ)
  let B (t : J) := {x : X | ∃ c, ∀ y, dist y x < t.1.val →
    v y ≤ 1 ∧ (P y → u c y ≤ t.2.1.val * v y ^ t.2.2.val)}
  have hm (a b : J) (hr : b.1.val ≤ a.1.val) (hK : a.2.1.val ≤ b.2.1.val)
      (hα : b.2.2.val ≤ a.2.2.val) : interior (B a) ⊆ interior (B b) := by
    apply interior_mono
    rintro x ⟨c,hc'⟩
    refine ⟨c,fun y hy => ?_⟩
    obtain ⟨h₁,h₂⟩ := hc' y (hy.trans_le hr)
    exact ⟨h₁,fun hp => (h₂ hp).trans
      (holder_mono (hn y) h₁ a.2.1.property hK b.2.2.property hα)⟩
  have hdir : Directed (· ⊆ ·) (fun t => interior (B t)) := by
    intro a b
    let c : J := (⟨min a.1.val b.1.val,lt_min a.1.property b.1.property⟩,
      ⟨max a.2.1.val b.2.1.val,le_trans a.2.1.property (le_max_left _ _)⟩,
      ⟨min a.2.2.val b.2.2.val,lt_min a.2.2.property b.2.2.property⟩)
    exact ⟨c,hm a c (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
      hm b c (min_le_right _ _) (le_max_right _ _) (min_le_right _ _)⟩
  have hcov : s ⊆ ⋃ t, interior (B t) := by
    intro x hx
    obtain ⟨c,K,α,hK,hα,h'⟩ := h x hx
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      (((hc.tendsto x).eventually_lt_const ((hz x hx).trans_lt zero_lt_one)).and h')
    refine mem_iUnion.mpr ⟨(⟨r/2,half_pos hr⟩,⟨K,hK⟩,⟨α,hα⟩),mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Metric.mem_nhds_iff.mpr ⟨r/2,half_pos hr,fun y hy => ⟨c,fun z hz' => ?_⟩⟩
    have hzx : dist z x < r := (dist_triangle z y x).trans_lt
      ((add_lt_add hz' (mem_ball.mp hy)).trans_eq (add_halves r))
    exact ⟨(hb (mem_ball.mpr hzx)).1.le,(hb (mem_ball.mpr hzx)).2⟩
  let : Nonempty J := ⟨(⟨1,zero_lt_one⟩,⟨0,le_refl _⟩,⟨1,zero_lt_one⟩)⟩
  obtain ⟨t,ht⟩ := hs.elim_directed_cover (fun i => interior (B i))
    (fun _ => isOpen_interior) hcov hdir
  refine ⟨t.1.val,t.2.1.val,t.2.2.val,t.1.property,t.2.1.property,t.2.2.property,fun x hx => ?_⟩
  obtain ⟨c,hc'⟩ : x ∈ B t := interior_subset (ht hx)
  exact ⟨c,fun y hy => (hc' y hy).2⟩

variable {A : AnosovSplitting I f S U}

theorem ProjectedLog.uniform [CompactSpace M] (hproj : A.ProjectedLog E log) :
    ∃ r K α : ℝ, 0 < r ∧ 0 ≤ K ∧ 0 < α ∧ ∀ x : M, ∃ e : ∀ y : M, S y ≃ₗᵢ[ℝ] E,
      ∀ y z, dist y x < r → dist z x < r →
        dist (e y (A.proj y (log y z))) (e x (A.proj x (log x z))) ≤ K * dist x y ^ α := by
  let i (x : M) := (x,x,x)
  let u (e : ∀ y : M, S y ≃ₗᵢ[ℝ] E) (t : M × M × M) :=
    dist (e t.2.1 (A.proj t.2.1 (log t.2.1 t.2.2))) (e t.1 (A.proj t.1 (log t.1 t.2.2)))
  have hc : Continuous i := continuous_id.prodMk (continuous_id.prodMk continuous_id)
  obtain ⟨r,K,α,hr,hK,hα,h⟩ := compact_holder (isCompact_range hc) (fun _ => True) u
    (fun t => dist t.1 t.2.1) (continuous_fst.dist continuous_snd.fst) (fun _ => dist_nonneg)
    (by rintro _ ⟨x,rfl⟩; exact dist_self _) (by
      rintro _ ⟨x,rfl⟩
      obtain ⟨e,K,α,hK,hα,h⟩ := hproj x
      exact ⟨e,K,α,hK,hα,h.mono fun _ hy _ => hy⟩)
  refine ⟨r,K,α,hr,hK,hα,fun x => ?_⟩
  obtain ⟨e,he⟩ := h _ (mem_range_self x)
  exact ⟨e,fun y z hy hz => he (x,y,z) (max_lt ((dist_self _).trans_lt hr) (max_lt hy hz))
    trivial⟩

/-- The target and source changes of basis are evaluated at the two
centers. In particular the isometry never depends on the endpoint. -/
theorem ProjectedLog.compare [CompactSpace M] (hproj : A.ProjectedLog E log)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I) (hlog : F.CommonLog I log) :
    ∃ r K α : ℝ, 0 < r ∧ 0 ≤ K ∧ 0 < α ∧ ∀ p q, ∃ O : E ≃ₗᵢ[ℝ] E,
      ∀ x, dist x (F.π p) < r → dist x (F.π q) < r →
        dist (F.χ q x).1 (O (F.χ p x).1) ≤ K * dist (F.π p) (F.π q) ^ α := by
  obtain ⟨r,K,α,hr,hK,hα,h⟩ := hproj.uniform
  refine ⟨min F.d (r/2),K,α,lt_min F.radius (half_pos hr),hK,hα,fun p q => ?_⟩
  obtain ⟨e,he⟩ := h (F.π p)
  let J (t : T) := (adapt.stableFrame smooth t).trans (e (F.π t))
  refine ⟨(J p).trans (J q).symm,fun x hp hq => ?_⟩
  have hpq : dist (F.π q) (F.π p) < r :=
    (dist_triangle_left _ _ x).trans_lt
      ((add_lt_add (lt_min_iff.mp hq).2 (lt_min_iff.mp hp).2).trans_eq (add_halves r))
  have hh := he (F.π q) x hpq ((lt_min_iff.mp hp).2.trans (half_lt_self hr))
  rw [hlog.proj_eq A adapt smooth (lt_min_iff.mp hq).1,
    hlog.proj_eq A adapt smooth (lt_min_iff.mp hp).1] at hh
  rw [← (J q).isometry.dist_eq (F.χ q x).1,LinearIsometryEquiv.trans_apply (J p),
    LinearIsometryEquiv.apply_symm_apply]
  exact hh

variable (A)

theorem horizontal_of_projectedLog [CompactSpace M]
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    (hlog : F.CommonLog I log) (hproj : A.ProjectedLog E log)
    {r K α : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hα : 0 < α)
    (hD : ∀ p q, f (F.π p) = F.π q → ∀ z, ‖z‖ ≤ r →
      ‖(ContinuousLinearMap.fst ℝ E V).comp (F.D f p q z) -
        (ContinuousLinearMap.fst ℝ E V).comp (F.D f p q 0)‖ ≤ K * ‖z‖ ^ α) :
    Nonempty (F.Horizontal f) := by
  obtain ⟨s,L,β,hs,hL,hβ,h⟩ := hproj.compare adapt smooth hlog
  let d := min (min r s) (1/2)
  have hd : 0 < d := lt_min (lt_min hr hs) (by norm_num)
  have h₁ : d ≤ 1/2 := min_le_right _ _
  have hγ := lt_min hα hβ
  refine ⟨d,max K L,min α β,hd,le_trans hK (le_max_left _ _),hγ,?_,?_⟩
  · intro p q he z hz
    have hz' := hz.trans ((min_le_left _ _).trans (min_le_left _ _))
    exact (hD p q he z hz').trans (holder_mono (norm_nonneg _)
      ((hz.trans h₁).trans (by norm_num)) hK (le_max_left _ _) hγ (min_le_left _ _))
  intro p q
  obtain ⟨O,hO⟩ := h p q
  refine ⟨O,fun x hp hq => ?_⟩
  have hds : d ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hpq : dist (F.π p) (F.π q) ≤ 1 :=
    (dist_triangle_left _ _ x).trans
      ((add_le_add (hp.le.trans h₁) (hq.le.trans h₁)).trans_eq (add_halves _))
  exact (hO x (hp.trans_le hds) (hq.trans_le hds)).trans
    (holder_mono dist_nonneg hpq hL (le_max_right _ _) hγ (min_le_right _ _))

/-- A local derivative estimate only along the exact pairs. Its constants
and exponent can vary independently of the projected logarithm estimates. -/
theorem horizontal_of_local_derivative [CompactSpace M] [CompactSpace T]
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    (hlog : F.CommonLog I log) (hproj : A.ProjectedLog E log)
    (hD : ∀ p q, f (F.π p) = F.π q → ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
      ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0), f (F.π t.1.1) = F.π t.1.2 →
        ‖(ContinuousLinearMap.fst ℝ E V).comp (F.D f t.1.1 t.1.2 t.2) -
          (ContinuousLinearMap.fst ℝ E V).comp (F.D f t.1.1 t.1.2 0)‖ ≤ K * ‖t.2‖ ^ α) :
    Nonempty (F.Horizontal f) := by
  have hc : IsCompact (F.exactPairs f) :=
    (isClosed_eq (f.continuous.comp (F.proj.comp continuous_fst))
      (F.proj.comp continuous_snd)).isCompact
  let u (_ : Unit) (t : (T × T) × E × V) :=
    ‖(ContinuousLinearMap.fst ℝ E V).comp (F.D f t.1.1 t.1.2 t.2) -
      (ContinuousLinearMap.fst ℝ E V).comp (F.D f t.1.1 t.1.2 0)‖
  obtain ⟨r,K,α,hr,hK,hα,h⟩ := compact_holder
    (hc.prod (isCompact_singleton (x := (0 : E × V))))
    (fun t => f (F.π t.1.1) = F.π t.1.2) u (fun t => ‖t.2‖)
    continuous_snd.norm (fun _ => norm_nonneg _)
    (by rintro ⟨t,z⟩ ⟨_,hz⟩; change z = 0 at hz; subst z; exact norm_zero)
    (by
      rintro ⟨⟨p,q⟩,z⟩ ⟨he,hz⟩
      change z = 0 at hz
      subst z
      exact ⟨(),hD p q he⟩)
  refine A.horizontal_of_projectedLog adapt smooth hlog hproj (half_pos hr) hK hα ?_
  intro p q he z hz
  obtain ⟨_,ht⟩ := h ((p,q),0) ⟨he,mem_singleton _⟩
  exact ht ((p,q),z) (max_lt ((dist_self _).trans_lt hr)
    ((dist_zero_right _).trans_lt (hz.trans_lt (half_lt_self hr)))) he

end AnosovSplitting
end OneSided
