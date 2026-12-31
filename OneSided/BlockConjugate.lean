module

public import OneSided.BlockRemainder
public import OneSided.UniformGraph
public import OneSided.GraphTransition

/-!
# Independent isometric changes of the horizontal frames

The rotations can vary arbitrarily with the centers. Near a zero input
they preserve its distance to zero exactly. This suffices to transport
all the ambient germs without assuming a continuous choice of frames.
-/

@[expose] public section

open Filter Function Set Topology
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M}
  (B : BlockCharts f E V) (O : M → E ≃ₗᵢ[ℝ] E)

/-- Change the horizontal coordinates and leave the vertical ones fixed. -/
def turn (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃ₗᵢ[ℝ] E) : E × V ≃ₗᵢ[ℝ] E × V where
  toFun z := (e z.1,z.2)
  invFun z := (e.symm z.1,z.2)
  left_inv z := Prod.ext (e.symm_apply_apply _) rfl
  right_inv z := Prod.ext (e.apply_symm_apply _) rfl
  map_add' z w := Prod.ext (map_add e _ _) rfl
  map_smul' r z := Prod.ext (map_smul e _ _) rfl
  norm_map' z := by change ‖(e z.1,z.2)‖ = ‖z‖; simp only [Prod.norm_def,e.norm_map]

omit [MetricSpace M] in
private theorem turn_tendsto {ι : Type*} {l : Filter ι} {v : ι → E × V}
    (k : ι → M) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => turn V (O (k i)) (v i)) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  simpa only [dist_zero_right,LinearIsometryEquiv.norm_map] using hv

def turnMap (O : M → E ≃ₗᵢ[ℝ] E) (x y : M)
    (T : E × V →L[ℝ] E × V) : E × V →L[ℝ] E × V :=
  ((turn V (O y)).symm : E × V →L[ℝ] E × V).comp
    (T.comp (turn V (O x) : E × V →L[ℝ] E × V))

private theorem turn_error (x y : M) (T : E × V →L[ℝ] E × V) :
    ‖turnMap O x y T -
      (FiberCocycle.inFrames (O x).symm (O y).symm (B.P x y)).toContinuousLinearMap.prodMap
        (B.Q x y).toContinuousLinearMap‖ =
      ‖T - (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap‖ := by
  let L := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  have h : turnMap O x y T -
      (FiberCocycle.inFrames (O x).symm (O y).symm (B.P x y)).toContinuousLinearMap.prodMap
        (B.Q x y).toContinuousLinearMap = turnMap O x y (T-L) := by
    apply ContinuousLinearMap.ext; intro z; apply Prod.ext
    · change (O y).symm (T (turn V (O x) z)).1 - (O y).symm (L (turn V (O x) z)).1 =
        (O y).symm ((T (turn V (O x) z)).1 - (L (turn V (O x) z)).1)
      rw [map_sub]
    · rfl
  rw [h,turnMap,ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Arbitrary pointwise horizontal rotations preserve all block
hypotheses, with the original constants. -/
def conjugate : BlockCharts f E V where
  φ x z := B.φ x (turn V (O x) z)
  center x := by rw [map_zero,B.center]
  A := B.A
  B := B.B
  posA := B.posA
  posB := B.posB
  ρ := B.ρ
  pos := B.pos
  lift x y h := by
    obtain ⟨z,hz,hb⟩ := B.lift x y h
    exact ⟨(turn V (O x)).symm z,by rw [LinearIsometryEquiv.apply_symm_apply,hz],
      (LinearIsometryEquiv.norm_map _ _).trans_le hb⟩
  ψ x y z := (turn V (O y)).symm (B.ψ x y (turn V (O x) z))
  D x y z := turnMap O x y (B.D x y (turn V (O x) z))
  P x y := FiberCocycle.inFrames (O x).symm (O y).symm (B.P x y)
  Q := B.Q
  a := B.a
  b := B.b
  tolerance := B.tolerance
  lt := B.lt
  deriv x := by
    have idt : Tendsto (id : M × M × E × V → _) (𝓝 (x,f x,0)) (𝓝 (x,f x,0)) := tendsto_id
    have ht := idt.fst_nhds.prodMk_nhds (idt.snd_nhds.fst_nhds.prodMk_nhds
      (turn_tendsto O Prod.fst idt.snd_nhds.snd_nhds))
    filter_upwards [ht.eventually (B.deriv x)] with t h
    let u := turn V (O t.1)
    let v := (turn V (O t.2.1)).symm
    have hi := h.comp t.2.2 (f := (u : E × V →L[ℝ] E × V))
      (u : E × V →L[ℝ] E × V).hasFDerivAt
    exact (v : E × V →L[ℝ] E × V).hasFDerivAt.comp t.2.2 hi
  error x := by
    have idt : Tendsto (id : M × M × E × V → _) (𝓝 (x,f x,0)) (𝓝 (x,f x,0)) := tendsto_id
    have ht := idt.fst_nhds.prodMk_nhds (idt.snd_nhds.fst_nhds.prodMk_nhds
      (turn_tendsto O Prod.fst idt.snd_nhds.snd_nhds))
    refine ((B.error x).comp ht).congr' (Eventually.of_forall ?_)
    intro t
    exact (B.turn_error O t.1 t.2.1 (B.D t.1 t.2.1 (turn V (O t.1) t.2.2))).symm
  germ x := by
    have idt : Tendsto (id : M × M × (E × V) × (E × V) → _) (𝓝 (x,f x,0,0)) (𝓝 (x,f x,0,0)) := tendsto_id
    have ht := idt.fst_nhds.prodMk_nhds (idt.snd_nhds.fst_nhds.prodMk_nhds
      ((turn_tendsto O Prod.fst idt.snd_nhds.snd_nhds.fst_nhds).prodMk_nhds
      (turn_tendsto O (fun t => t.2.1) idt.snd_nhds.snd_nhds.snd_nhds)))
    have ht' := idt.fst_nhds.prodMk_nhds (idt.snd_nhds.fst_nhds.prodMk_nhds
      ((turn_tendsto O Prod.fst idt.snd_nhds.snd_nhds.fst_nhds).prodMk_nhds
        (turn_tendsto O Prod.fst idt.snd_nhds.snd_nhds.snd_nhds)))
    filter_upwards [ht.eventually (B.germ x),ht'.eventually (B.germ x)] with t h h'
    refine ⟨(FiberCocycle.inFrames_norm _ _ _).trans_le h.1,h.2.1,?_,?_⟩
    · rw [← (turn V (O t.1)).isometry.dist_eq t.2.2.1 t.2.2.2]
      exact h'.2.2.1
    · rw [LinearIsometryEquiv.symm_apply_eq]
      exact h.2.2.2

theorem conjugate_φ (x : M) (z : E × V) :
    (B.conjugate O).φ x z = B.φ x (O x z.1,z.2) := rfl

theorem conjugate_segment (n : ℕ) (x : M) :
    segment f (B.conjugate O).stable n x =
      FiberCocycle.inFrames (O x).symm (O (f^[n] x)).symm (segment f B.stable n x) := by
  induction n with
  | zero =>
    ext z
    exact ((O x).symm_apply_apply z).symm
  | succ n ih =>
    rw [segment,ih,segment,iterate_succ_apply']
    ext z
    change (O (f (f^[n] x))).symm (B.stable (f^[n] x)
      (O (f^[n] x) ((O (f^[n] x)).symm (segment f B.stable n x (O x z))))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl

theorem conjugate_zeroRate : (B.conjugate O).ZeroRate ↔ B.ZeroRate := by
  have e (n : ℕ) (x : M) : distortion ((B.conjugate O).stableDerivative n x) =
      distortion (B.stableDerivative n x) := by
    rw [stableDerivative_eq,stableDerivative_eq,B.conjugate_segment O,
      FiberCocycle.inFrames_distortion]
    rfl
  simp only [ZeroRate,e]

def rotatedFrames (J : M → M → E ≃ₗᵢ[ℝ] E) (x y : M) : E ≃ₗᵢ[ℝ] E :=
  (O y).trans (J x y)

variable {B} {J : M → M → E ≃ₗᵢ[ℝ] E}

def HolderChords.conjugate (G : B.HolderChords J) :
    (B.conjugate O).HolderChords (rotatedFrames O J) where
  r := G.r
  K := G.K
  α := G.α
  radius := G.radius
  positive := G.positive
  nonneg := G.nonneg
  derivative x z hz := by
    let u := turn V (O x)
    let v := (O (f x)).symm
    let d := (ContinuousLinearMap.fst ℝ E V).comp (B.D x (f x) (u z)) -
      (B.stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)
    have e : (ContinuousLinearMap.fst ℝ E V).comp ((B.conjugate O).D x (f x) z) -
        ((B.conjugate O).stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V) =
        (v : E →L[ℝ] E).comp (d.comp (u : E × V →L[ℝ] E × V)) := by
      apply ContinuousLinearMap.ext
      intro w
      change v ((B.D x (f x) (u z) (u w)).1) - v (B.stable x (u w).1) =
        v ((B.D x (f x) (u z) (u w)).1 - B.stable x (u w).1)
      rw [map_sub]
    rw [e,ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,← u.norm_map z]
    exact G.derivative x (u z) ((u.norm_map z).trans_le hz)
  compare x y z w hz hw hxy := by
    let u := turn V (O x)
    let v := turn V (O y)
    have h := G.compare x y (u z) (v w) ((u.norm_map z).trans_le hz)
      ((v.norm_map w).trans_le hw) hxy
    change dist w.1 ((O y).symm ((J x y).symm (J x x (O x z.1)))) ≤ _
    rw [← (O y).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply]
    exact h

theorem HorizontalMetric.conjugate (h : B.HorizontalMetric) : (B.conjugate O).HorizontalMetric := by
  intro x t ht
  let k (z : E × E × V) := (O x z.1,O x z.2.1,z.2.2)
  have hk : Tendsto k (𝓝 (0,0,0)) (𝓝 (0,0,0)) := by
    have hc : Continuous k := by unfold k; fun_prop
    simpa only [k,map_zero] using hc.tendsto (0,0,0)
  filter_upwards [hk.eventually (h x t ht)] with z hz
  rw [← (O x).isometry.dist_eq z.1 z.2.1]
  exact hz

end OneSided.BlockCharts

namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M}
  {B : BlockCharts f E V} (O : M → E ≃ₗᵢ[ℝ] E)

theorem UniformHorizontalMetric.conjugate (h : B.UniformHorizontalMetric) :
    (B.conjugate O).UniformHorizontalMetric := by
  intro t ht
  obtain ⟨r,hr,hs⟩ := h t ht
  refine ⟨r,hr,fun x u v w hu hv hw => ?_⟩
  rw [← (O x).isometry.dist_eq u v]
  exact hs x (O x u) (O x v) w ((O x).norm_map u |>.trans_lt hu)
    ((O x).norm_map v |>.trans_lt hv) hw

theorem StrictTransitions.conjugate (h : B.StrictTransitions) :
    (B.conjugate O).StrictTransitions := by
  obtain ⟨r,hr,hs⟩ := h
  refine ⟨r,hr,fun a x hax => ?_⟩
  obtain ⟨L,hL⟩ := hs a x hax
  let T : E × V →L[ℝ] E × V := turn V (O a)
  let U : E →L[ℝ] E := (O x).symm
  have hD : HasStrictFDerivAt (fun z => (B.ψ a x z).1) L (T 0) := by rwa [map_zero]
  exact ⟨U.comp (L.comp T),U.hasStrictFDerivAt.comp _ (hD.comp _ T.hasStrictFDerivAt)⟩

end OneSided.BlockCharts
