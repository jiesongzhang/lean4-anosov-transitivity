module

public import OneSided.VectorModelGraph

/-!
# Extension of arbitrary lattice homomorphisms

A homomorphism from a uniform lattice into a simply connected nilpotent
group need not have discrete range. Its graph is nevertheless discrete.
The real hull of this graph has trivial vertical kernel, so it is itself
the graph of a homomorphism, linear in exponential coordinates.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup
open scoped Pointwise

variable {G W H V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Group H] [TopologicalSpace H] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (P : GroupChart W G) (Q : GroupChart V H)

/-- Cartesian product of exponential charts, with independent factors. -/
def prodChart : GroupChart (W × V) (G × H) where
  Exp := P.Exp.prodCongr Q.Exp
  zero := Prod.ext P.zero Q.zero
  line v s t := Prod.ext (P.line v.1 s t) (Q.line v.2 s t)
  smooth := by
    have h : ContDiff ℝ 1 (id : (W × V) × (W × V) → (W × V) × (W × V)) := contDiff_id
    exact (P.smooth.comp (h.fst.fst.prodMk h.snd.fst)).prodMk
      (Q.smooth.comp (h.fst.snd.prodMk h.snd.snd))

variable {Γ : Type*} [Group Γ] {N : Subgroup Γ} (i : N →* G)
    (hi : Injective i) (hd : IsDiscrete (i.range : Set G))
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)
    (f : N →* H) {K : Subgroup (G × H)}

include hi hd in
theorem discrete_hom_graph : IsDiscrete ((i.prod f).range : Set (G × H)) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨n,rfl⟩
  obtain ⟨U,ho,hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ ⟨n,rfl⟩
  refine ⟨Prod.fst ⁻¹' U, ho.preimage continuous_fst, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,⟨m,rfl⟩⟩
    have he : i m ∈ U ∩ (i.range : Set G) := ⟨hy, ⟨m,rfl⟩⟩
    rw [hU, Set.mem_singleton_iff, hi.eq_iff] at he
    rw [he]
    rfl
  · rintro rfl
    have he : i n ∈ U ∩ (i.range : Set G) := by rw [hU]; rfl
    exact ⟨he.1,⟨n,rfl⟩⟩

variable [FiniteDimensional ℝ V] [Group.IsNilpotent H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]

include P Q hi hd in
theorem vertical_hom_kernel (hr : Reps (i.prod f).range K)
    (y : H) (hy : ((1:G),y) ∈ K) : y = 1 := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  obtain ⟨C,hC,-,hh⟩ := hr
  have hs := MalcevLattice.proper_of_discrete i hi hd _ (hC.image continuous_fst).inv
  have hcomp := (hs.image f).isCompact.mul (hC.image continuous_snd)
  symm
  apply Q.equal_of_compact_powers _ _ hcomp
  intro k
  simp only [one_pow,inv_one,one_mul]
  obtain ⟨_,⟨n,rfl⟩,c,hc,he⟩ := hh _ (K.pow_mem hy k)
  have h1 : i n * c.1 = 1 := by simpa using congrArg Prod.fst he
  have h2 : f n * c.2 = y^k := by simpa using congrArg Prod.snd he
  refine Set.mem_mul.mpr ⟨_,⟨n,?_,rfl⟩,_,⟨c,hc,rfl⟩,h2⟩
  show (i n)⁻¹ ∈ Prod.fst '' C
  exact ⟨c,hc,eq_inv_of_mul_eq_one_right h1⟩

variable [FiniteDimensional ℝ W] [Group.IsNilpotent G]

include hi hd hk in
theorem hom_linear_graph (r : Rooted K) (hc : IsClosed (K : Set (G × H)))
    (hr : Reps (i.prod f).range K) (hl : (i.prod f).range ≤ K) :
    ∃ L : W →L[ℝ] V, ∀ x y, (P.Exp x, Q.Exp y) ∈ K ↔ L x = y := by
  let U := (P.prodChart Q).logSpace K r hc
  let a := (LinearMap.fst ℝ W V).domRestrict U
  let b := (LinearMap.snd ℝ W V).domRestrict U
  have hn (n : N) : (P.Exp.symm (i n), Q.Exp.symm (f n)) ∈ U := by
    change (P.Exp (P.Exp.symm (i n)), Q.Exp (Q.Exp.symm (f n))) ∈ K
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact hl ⟨n,rfl⟩
  have ha : Surjective a := by
    intro v
    have hs := P.log_span i hk (U.map (LinearMap.fst ℝ W V)) (fun n =>
      Submodule.mem_map.mpr ⟨_,hn n,rfl⟩) v
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hs
    exact ⟨⟨w,hw⟩,he⟩
  have hai : Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨x,y⟩,hxy⟩ (hx : x=0)
    change (P.Exp x,Q.Exp y) ∈ K at hxy
    rw [hx,P.zero] at hxy
    have hy := P.vertical_hom_kernel Q i hi hd f _ hxy (hr := hr)
    have hy' : y = 0 := Q.Exp.injective (hy.trans Q.zero.symm)
    exact Subtype.ext (Prod.ext hx hy')
  let A := LinearEquiv.ofBijective a ⟨hai,ha⟩
  refine ⟨(b.comp A.symm.toLinearMap).toContinuousLinearMap,?_⟩
  intro x y
  change (x,y) ∈ U ↔ b (A.symm x) = y
  constructor
  · intro h
    let w : U := ⟨(x,y),h⟩
    change b (A.symm (A w)) = b w
    rw [A.symm_apply_apply]
  · intro h
    have he : (A.symm x).val = (x,y) := Prod.ext (A.apply_symm_apply x) h
    exact he ▸ (A.symm x).property

include hi hd hk in
theorem extend_lattice_hom :
    ∃ (F : G →ₜ* H) (L : W →L[ℝ] V), (∀ n, F (i n) = f n) ∧
      ∀ v, F (P.Exp v) = Q.Exp (L v) := by
  obtain ⟨K,r,hc,hr,hl⟩ := (P.prodChart Q).hull (discrete_hom_graph i hi hd f)
  obtain ⟨L,hL⟩ := P.hom_linear_graph Q i hi hd hk f r hc hr hl
  let F (x : G) := Q.Exp (L (P.Exp.symm x))
  have he (x : G) (y : H) : (x,y) ∈ K ↔ F x = y := by
    obtain ⟨v,rfl⟩ := P.Exp.surjective x
    obtain ⟨w,rfl⟩ := Q.Exp.surjective y
    unfold F
    rw [hL, Homeomorph.symm_apply_apply, Q.Exp.injective.eq_iff]
  have hm (x y : G) : F (x*y) = F x * F y :=
    (he _ _).mp (K.mul_mem ((he x _).mpr rfl) ((he y _).mpr rfl))
  have hF : Continuous F := Q.Exp.continuous.comp (L.continuous.comp P.Exp.symm.continuous)
  exact ⟨⟨⟨⟨F,(he 1 1).mp K.one_mem⟩,hm⟩,hF⟩,L,
    fun n => (he _ _).mp (hl ⟨n,rfl⟩),fun v => by change F _ = _; simp [F]⟩

end OneSided.LogCoordinates.GroupChart
