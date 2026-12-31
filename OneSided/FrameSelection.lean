module

public import OneSided.FrameAtlas

/-!
# From compact families to one-step block charts

For nearby centers choose the two diagonal blocks at a nearest exact
pair of frames. The choice converges to the original pair at each
point of the graph. Compactness then gives the required estimate even
when the section selecting the frames is discontinuous.
-/

@[expose] public section
open Function Filter Topology Metric Set
open scoped NNReal
namespace OneSided.FrameAtlas

variable {M T E V : Type} [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (F : FrameAtlas M T E V)

variable [CompactSpace T]

theorem along {Z : Type} [TopologicalSpace Z] [Zero Z] (s : M → T)
    (hs : RightInverse s F.π) (x : M)
    {P : T × T → Z → Prop}
    (h : ∀ u ∈ F.exactPairs f, ∀ᶠ y : (T × T) × Z in 𝓝 (u,0), P y.1 y.2) :
    ∀ᶠ y : M × M × Z in 𝓝 (x,f x,0), P (s y.1,s y.2.1) y.2.2 := by
  let b (y : M × M × Z) := (y.1,y.2.1)
  let σ (w : M × M) := (s w.1,s w.2)
  let π (u : T × T) := (F.π u.1,F.π u.2)
  have hσ : RightInverse σ π := fun w => Prod.ext (hs w.1) (hs w.2)
  have hb : Continuous b := continuous_fst.prodMk continuous_snd.fst
  have hp : Continuous π := (F.proj.comp continuous_fst).prodMk (F.proj.comp continuous_snd)
  apply eventually_of_compact_fibers π hp σ hσ (hb.continuousAt (x := (x,f x,0)))
    (P := fun y u => P u y.2.2)
  intro u hu
  have he : u ∈ F.exactPairs f :=
    (congrArg f (congrArg Prod.fst hu)).trans (congrArg Prod.snd hu).symm
  have ht : Tendsto (fun y : (M × M × Z) × T × T => (y.2,y.1.2.2))
      (𝓝 ((x,f x,0),u)) (𝓝 (u,0)) :=
    (continuous_snd.prodMk continuous_fst.snd.snd).tendsto _
  exact ht.eventually (h u he)

def NearDifferentiable (f : M ≃ₜ M) : Prop :=
  ∀ u ∈ F.exactPairs f, ∀ᶠ y : (T × T) × E × V in 𝓝 (u,0),
    DifferentiableAt ℝ (F.step f y.1.1 y.1.2) y.2

variable [Nonempty M] {a : ℝ≥0}

set_option backward.isDefEq.respectTransparency false in
theorem blocks (s : M → T) (hs : RightInverse s F.π)
    (hd : F.Diagonal f a) (hj : F.Joint f) (hh : F.NearDifferentiable f) :
    ∃ B : BlockCharts f E V, B.φ = F.φ ∘ s ∧ B.D = (fun x y => F.D f (s x) (s y)) ∧
      B.ψ = fun x y => F.step f (s x) (s y) := by
  have hc : IsCompact (F.exactPairs f) :=
    (isClosed_eq (f.continuous.comp (F.proj.comp continuous_fst))
      (F.proj.comp continuous_snd)).isCompact
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have he : (F.exactPairs f).Nonempty :=
    ⟨(s x₀,s (f x₀)),(congrArg f (hs _)).trans (hs _).symm⟩
  obtain ⟨r,hr,hc'⟩ := nearest_on_compact hc he
  choose P Q hPQ using fun u => hd.block _ _ (hr u)
  let σ (x y : M) := (s x,s y)
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hd.lt
  refine ⟨{
    φ := F.φ ∘ s
    center := fun x => (F.center _).trans (hs x)
    A := F.A
    B := F.B
    posA := F.posA
    posB := F.posB
    ρ := F.d
    pos := F.radius
    lift := ?_
    ψ := fun x y => F.step f (s x) (s y)
    D := fun x y => F.D f (s x) (s y)
    P := fun x y => P (σ x y)
    Q := fun x y => Q (σ x y)
    a := a
    b := c - a
    tolerance := tsub_pos_of_lt hc₁
    lt := by rw [add_tsub_cancel_of_le hc₁.le]; exact hc₂
    deriv := ?_
    error := ?_
    germ := ?_
  },rfl,rfl,rfl⟩
  · intro x y hxy
    have hx : dist (F.π (s x)) y < F.d := by rwa [hs x]
    exact ⟨F.χ (s x) y,F.right _ _ hx, by simpa only [hs x] using F.lift _ _ hx⟩
  · intro x
    exact F.along (f := f) s hs x (P := fun u z =>
      HasFDerivAt (F.step f u.1 u.2) (F.D f u.1 u.2 z) z)
      (fun u hu => (hh u hu).mono fun _ hy => hy.hasFDerivAt)
  · intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply F.along (f := f) s hs x (P := fun u z => dist
      ‖F.D f u.1 u.2 z - (P u).toContinuousLinearMap.prodMap (Q u).toContinuousLinearMap‖ 0 < ε)
    intro u hu
    obtain ⟨hr₁,hr₂⟩ := hc' u hu
    have ht : Tendsto (fun y : (T × T) × E × V => (r y.1,(0 : E × V)))
        (𝓝 (u,0)) (𝓝 (u,0)) := by
      have ht : Tendsto r (𝓝 u) (𝓝 u) := by simpa only [hr₁] using hr₂.tendsto
      exact (ht.comp (continuous_fst.tendsto (u,(0 : E × V)))).prodMk_nhds tendsto_const_nhds
    have h := (hj u.1 u.2 hu).tendsto
    have hg := h.sub (h.comp ht)
    rw [sub_self] at hg
    have hn : Tendsto (fun L : E × V →L[ℝ] E × V => ‖L‖) (𝓝 0) (𝓝 0) := by
      have hl : Continuous (fun L : E × V →L[ℝ] E × V => ‖L‖) :=
        @continuous_norm (E × V →L[ℝ] E × V) _
      have ht₀ := hl.tendsto 0
      rw [show ‖(0 : E × V →L[ℝ] E × V)‖ = 0 from @norm_zero (E × V →L[ℝ] E × V) _] at ht₀
      exact ht₀
    have hb := hn.comp hg
    filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with y hy
    rw [← (hPQ y.1).1]
    exact hy
  · intro x
    apply F.along (f := f) s hs x (Z := (E × V) × (E × V)) (P := fun u zw =>
      ‖(P u).toContinuousLinearMap‖ ≤ (a : ℝ) ∧
      ‖(Q u).symm.toContinuousLinearMap‖ ≤ (a : ℝ) ∧
      dist (F.φ u.1 zw.1) (F.φ u.1 zw.2) ≤ F.A * dist zw.1 zw.2 ∧
      (f (F.φ u.1 zw.1) = F.φ u.2 zw.2 ↔ F.step f u.1 u.2 zw.1 = zw.2))
    intro u hu
    have ht : Tendsto (fun y : (T × T) × (E × V) × E × V => (y.1,y.2.1))
        (𝓝 (u,0)) (𝓝 (u,0)) := (continuous_fst.prodMk continuous_snd.fst).tendsto _
    filter_upwards [ht.eventually (F.near (p := u.1) (q := u.2) hu),
      continuousAt_snd.eventually (ball_mem_nhds _ F.radius)] with y hy hz
    rw [dist_zero_right,Prod.norm_def,max_lt_iff] at hz
    refine ⟨(hPQ _).2.1,(hPQ _).2.2,F.chart _ _ _ hz.1 hz.2,fun e => ?_,fun e => ?_⟩
    · simp only [step,comp_apply,e,F.left _ _ hz.2]
    · rw [← e]
      exact (F.right _ _ hy).symm

end OneSided.FrameAtlas
