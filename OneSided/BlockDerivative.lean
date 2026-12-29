module

public import OneSided.BlockCharts
public import OneSided.LocalFrames

/-!
# The distortion of the stable derivative in moving coordinates

The derivative of the composed coordinate maps along the orbit has
horizontal restriction equal to the ordered product of the stable blocks.
Local isometric changes of frame need only make one step continuous.
-/

@[expose] public section
open Function Filter Topology
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M} (B : BlockCharts g S U)

theorem exact_center (x : M) : B.ψ x (g x) 0 = 0 :=
  (B.germ x).self_of_nhds.2.2.2.mp (by rw [B.center, B.center])

/-- Follow the chart changes at the true centers. -/
def travelMap (x : M) : ℕ → S × U → S × U
  | 0 => id
  | n + 1 => B.ψ (g^[n] x) (g (g^[n] x)) ∘ travelMap x n

theorem travel_zero (x : M) (n : ℕ) : B.travelMap x n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [travelMap, comp_apply, ih, B.exact_center]

/-- The full derivative exists and carries the horizontal subspace by
the stable product. This conclusion does not require finite dimensions. -/
theorem travel_derivative (x : M) (n : ℕ) :
    ∃ L : S × U →L[ℝ] S × U, HasFDerivAt (B.travelMap x n) L 0 ∧
      ∀ v, L (v,0) = (segment g B.stable n x v,0) := by
  induction n with
  | zero => exact ⟨_, hasFDerivAt_id _, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨L,hd,hl⟩ := ih
    have he := B.derivative_at_center (g^[n] x)
    rw [← B.travel_zero x n] at he
    refine ⟨_,he.comp _ hd,fun v => ?_⟩
    rw [ContinuousLinearMap.comp_apply, hl]
    exact Prod.ext rfl (map_zero (B.Q (g^[n] x) (g (g^[n] x))))

/-- These compositions express the actual iterate on a neighborhood of
the origin. No uniform radius in the length of the iterate is claimed. -/
theorem travel_germ (x : M) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0 : S × U), g^[n] (B.φ x z) = B.φ (g^[n] x) (B.travelMap x n z) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    obtain ⟨_,hn,_⟩ := B.travel_derivative x n
    obtain ⟨_,hm,_⟩ := B.travel_derivative x (n+1)
    have tn := hn.continuousAt.tendsto
    have tm := hm.continuousAt.tendsto
    rw [B.travel_zero] at tn tm
    have ht : Tendsto (fun z => (g^[n] x, g (g^[n] x), B.travelMap x n z,
        B.travelMap x (n+1) z)) (𝓝 0) (𝓝 (g^[n] x, g (g^[n] x), 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tn.prodMk_nhds tm))
    filter_upwards [ih, ht.eventually (B.germ _)] with z hz he
    rw [iterate_succ_apply', iterate_succ_apply' g n x, hz]
    exact he.2.2.2.mpr rfl

/-- This map is defined from the Fréchet derivative of the coordinate
iterate, independently of the product used to compute it. -/
noncomputable def horizontal (n : ℕ) (x : M) : S →L[ℝ] S :=
  (ContinuousLinearMap.fst ℝ S U).comp
    ((fderiv ℝ (B.travelMap x n) 0).comp (ContinuousLinearMap.inl ℝ S U))

theorem horizontal_eq (n : ℕ) (x : M) :
    B.horizontal n x = (segment g B.stable n x).toContinuousLinearMap := by
  obtain ⟨L,hd,hL⟩ := B.travel_derivative x n
  unfold horizontal
  rw [hd.fderiv]
  exact ContinuousLinearMap.ext fun v => congrArg Prod.fst (hL v)

/-- A linear equivalence with the computed derivative as its forward map.
The inverse is the inverse of this same orbit segment. -/
noncomputable def stableDerivative (n : ℕ) (x : M) : S ≃L[ℝ] S where
  toFun := B.horizontal n x
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := (segment g B.stable n x).symm
  left_inv := by
    rw [B.horizontal_eq]
    exact (segment g B.stable n x).left_inv
  right_inv := by
    rw [B.horizontal_eq]
    exact (segment g B.stable n x).right_inv
  continuous_toFun := (B.horizontal n x).continuous
  continuous_invFun := (segment g B.stable n x).symm.continuous

theorem stableDerivative_eq (n : ℕ) (x : M) :
    B.stableDerivative n x = segment g B.stable n x := by
  ext v
  exact congrArg (fun L : S →L[ℝ] S => L v) (B.horizontal_eq n x)

variable [FiniteDimensional ℝ S] (J : M → M → S ≃ₗᵢ[ℝ] S)
  (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)

include hJ in
theorem regular (n : ℕ) : Continuous fun x => distortion (segment g B.stable n x) := by
  let F := FiberCocycle.ofLocalFrames g.continuous hJ
  let K (_ : M) := LinearIsometryEquiv.refl ℝ S
  have e : (F.framed K).step = B.stable := by
    funext x
    ext v
    rfl
  rw [← e]
  exact (F.framed K).regular n

/-- Only one-step continuity up to local isometric coordinate changes. -/
def cocycle (h : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J) :
    Cocycle (⇑g) S where
  step := B.stable
  continuous := g.continuous
  regular := B.regular J h

/-- Formulation of (1.1) using the derivative of each coordinate iterate. -/
def ZeroRate : Prop :=
  Tendsto (fun n : ℕ => Real.log (⨆ x, distortion (B.stableDerivative n x)) / (n : ℝ))
    atTop (𝓝 0)

theorem equation11_iff (h : FiberCocycle.ContinuousInFrames
    (g := ⇑g) (V := fun _ => S) B.stable J) :
    (B.cocycle J h).Equation11 ↔ B.ZeroRate := by
  simp only [Cocycle.Equation11, Cocycle.Ks, cocycle, ZeroRate, stableDerivative_eq]

end OneSided.BlockCharts
