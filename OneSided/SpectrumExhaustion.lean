module

public import OneSided.Classification
public import OneSided.RotatingPlane
public import OneSided.StableRoots
public import OneSided.SpectrumBridgeStability

/-!
# The stable list exhausts the nonexpanding ambient spectrum

The chart on the model stable subgroup and the ambient logarithm must
agree through a real-linear inclusion. The conclusion identifies the
spectrum by projection and the orbit-core criterion on the base.
Hyperbolicity of the ambient lift is not assumed in this step.
-/

@[expose] public section
noncomputable section
open Function Set Filter Topology Metric MeasureTheory
namespace OneSided

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Type} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} {D : AffineCover f G Γ}
  {S : Type*} [Group S] [MetricSpace S] [MeasurableSpace S]
  {L : S ≃* S} {μ : Measure S} {d : ℕ} {σ : Fin d → ℂ}

namespace ModelStable

omit [CompactSpace X] [MeasurableSpace S] in
theorem contracted (I : ModelStable D.L S) (hL : Semiconj I.incl L D.L) (s : S) :
    Tendsto (fun n : ℕ => L^[n] s) atTop (𝓝 1) := by
  rw [I.embedding.isInducing.tendsto_nhds_iff,map_one]
  simp only [comp_def,hL.iterate_right _ _]
  exact D.incl_stable I s

end ModelStable

namespace LogModel
variable {V M : Type*} [LieRing V] [LieAlgebra ℝ V] [TopologicalSpace V]
    [LieRing M] [LieAlgebra ℝ M] [LieAlgebra ℂ M] [IsScalarTower ℝ ℂ M]
    [ContinuousSMul ℝ V] [IsTopologicalAddGroup V] (J : LogModel D V M)
    (I : ModelStable D.L S) (hL : Semiconj I.incl L D.L)
    (T : SpectrumBridge.LogChart L μ σ)
    (b : RealCoords d →ₗ[ℝ] V) (hb : ∀ v, J.log (I.incl (T.Exp v)) = b v)

include hb

omit [CompactSpace X] [ContinuousSMul ℝ V] [IsTopologicalAddGroup V] [IsScalarTower ℝ ℂ M] in
theorem coordinate_injective : Injective b := by
  intro x y h
  rw [← hb,← hb] at h
  exact T.Exp.injective (I.embedding.injective (J.log.injective h))

omit [CompactSpace X] [ContinuousSMul ℝ V] [IsTopologicalAddGroup V] [IsScalarTower ℝ ℂ M] in
theorem origin : J.log 1 = 0 := by
  have h₀ : T.Exp 0 = 1 := by simpa using T.powers 0 0
  simpa only [h₀,map_one,map_zero] using hb 0

omit [CompactSpace X] [ContinuousSMul ℝ V] [IsTopologicalAddGroup V] [IsScalarTower ℝ ℂ M] in
theorem stable_coordinates (v : V)
    (hv : Tendsto (fun n : ℕ => D.L^[n] (J.log.symm v)) atTop (𝓝 1)) :
    v ∈ LinearMap.range b := by
  obtain ⟨s,hs⟩ := (I.stable _).mpr hv
  obtain ⟨u,rfl⟩ := T.Exp.surjective s
  exact ⟨u,by rw [← hb,hs,Homeomorph.apply_symm_apply]⟩

def coordinateMap (J : LogModel D V M) : V → V := fun v => J.log (D.L (J.log.symm v))

include hL in
omit [CompactSpace X] [ContinuousSMul ℝ V] [IsTopologicalAddGroup V] [IsScalarTower ℝ ℂ M] in
theorem restriction (v : RealCoords d) : J.coordinateMap (b v) = b (T.A v) := by
  rw [← hb,coordinateMap,Homeomorph.symm_apply_apply,← hL,← T.linearizes,hb]

variable {N : ℕ} (hN : 0 < N) (P : PathAtlas (power f N))
include hN P

omit [IsScalarTower ℝ ℂ M] in
/-- The nonexpanding real plane is contained in the indicated stable chart.
The scaling argument only uses that its image there is a vector subspace. -/
theorem plane_mem {x y : V} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (he : ∀ c, J.coordinateMap (rotatePair x y c) = rotatePair x y (z*c)) :
    x ∈ LinearMap.range b ∧ y ∈ LinearMap.range b := by
  let Y := fun c => J.log.symm (rotatePair x y c)
  have hY : Continuous Y := J.log.symm.continuous.comp
    ((Complex.continuous_re.smul continuous_const).sub
      (Complex.continuous_im.smul continuous_const))
  have h0 : Y 0 = 1 := by
    apply J.log.injective
    rw [J.origin I T b hb]
    simp [Y,rotatePair]
  have hiter (c : ℂ) : D.L (Y c) = Y (z*c) := by
    apply J.log.injective
    rw [show J.log (Y (z*c)) = rotatePair x y (z*c) from J.log.apply_symm_apply _]
    exact he c
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (D.trapped_convergence hN P Y hY h0 hz hiter)
  have hmem (c : ℂ) (h : ‖c‖ < δ) : rotatePair x y c ∈ LinearMap.range b :=
    J.stable_coordinates I T b hb _ (hsmall (show c ∈ ball (0 : ℂ) δ by
      rwa [mem_ball,dist_zero_right]))
  let t := δ/2
  have ht : 0 < t := half_pos hδ
  have hr : ‖(t : ℂ)‖ < δ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact half_lt_self hδ
  have hx : t • x ∈ LinearMap.range b := by simpa [rotatePair] using hmem t hr
  have hy : t • y ∈ LinearMap.range b := by
    have hu : ‖-(t : ℂ)*Complex.I‖ < δ := by simpa using hr
    simpa [rotatePair,Complex.mul_re,Complex.mul_im] using hmem _ hu
  exact ⟨(LinearMap.range b).smul_mem_iff ht.ne' |>.mp hx,
    (LinearMap.range b).smul_mem_iff ht.ne' |>.mp hy⟩

include hL in
/-- No missing unit roots and no artificial stable roots are needed as
an input for the comparison with the ambient Lie algebra. -/
theorem exhaust (form : IsRealForm J.ι.toLinearMap) (z : ℂ) (hz : J.A.HasEigenvalue z) :
    (∃ i, σ i = z) ∨ 1 < ‖z‖ := by
  by_cases h : 1 < ‖z‖
  · exact Or.inr h
  have hF (v : V) : J.ι.toLinearMap (J.coordinateMap v) = J.A (J.ι.toLinearMap v) := by
    change J.ι (J.log (D.L (J.log.symm v))) = J.A (J.ι v)
    rw [J.equivariant,Homeomorph.apply_symm_apply]
  obtain ⟨x,y,hne,he⟩ := form.eigen_orbit J.coordinateMap J.A hF hz
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := J.plane_mem I T b hb hN P (le_of_not_gt h) he
  have hin := J.coordinate_injective I T b hb
  refine Or.inl (T.A.mem_roots_of_pair T.roots ⟨u,v,?_,?_,?_⟩)
  · exact hne.imp (fun hn he => hn (by rw [he,map_zero])) (fun hn he => hn (by rw [he,map_zero]))
  · apply hin
    change b (T.A u) = _
    rw [← J.restriction I hL T b hb,map_sub,map_smul,map_smul]
    simpa [rotatePair] using he 1
  · apply hin
    change b (T.A v) = _
    rw [← J.restriction I hL T b hb,map_add,map_smul,map_smul]
    simpa [rotatePair,Complex.mul_re,Complex.mul_im] using he (-Complex.I)

end LogModel
end OneSided
