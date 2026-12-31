module

public import OneSided.PaperClassification
public import OneSided.ProductCoverCriterion

/-!
# The rank hypothesis in the manuscript

The ambient nontriviality needed for the intermediate statements follows
from positive stable rank. This intermediate lemma keeps the local and group
inputs explicit for separate checks.
-/

@[expose] public section
open Manifold Bundle Function Filter Topology
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)

include A

theorem nontrivial_of_stable (x : M) (h : 0 < Module.finrank ℝ (S x)) : Nontrivial M := by
  have : Nontrivial (S x) := Module.nontrivial_of_finrank_pos h
  obtain ⟨v,hv⟩ := exists_ne (0 : S x)
  have ht : v.val ∈ stableSpace I f x := (A.stable_eq x) ▸ v.property
  change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x v.val‖) atTop (𝓝 0) at ht
  by_contra! hm
  have he (n : ℕ) : f^[n] = id := funext fun _ => Subsingleton.elim _ _
  have hc : Tendsto (fun _ : ℕ => ‖v.val‖) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards with n
    rw [he n,mfderiv_id]
    rfl
  exact hv (Subtype.ext (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)))

variable [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (dimS : ∀ x : M, 2 ≤ Module.finrank ℝ (S x))
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))
    (localCharts : HasLocalCharts I f S U)

include hf hi dimS rate localCharts

/-- Theorem A, conditional on the three explicit inputs at the end. -/
theorem theoremA_of_inputs (growth : GrowthTheorem) (discrete : DiscreteRepresentationTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have := A.nontrivial_of_stable x (lt_of_lt_of_le (by decide) (dimS x))
  exact A.paper_classification hf hi localCharts rate growth discrete

/-- No group-theoretic hypotheses. This records the exact outstanding
group conclusion and the prescribed-action criterion on the same space. -/
theorem reduction (x : M) :
    Mixing f ∧ (∃ d : ℕ, ∀ y, PolynomialGrowth (FundamentalGroup M y) d) ∧
    ProductCover.BasedClassification f f ∧
    ((∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
        Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B) := by
  have := A.nontrivial_of_stable x (lt_of_lt_of_le (by decide) (dimS x))
  obtain ⟨mix,gr,iff⟩ := A.classification_criterion hf hi localCharts rate x
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ := localCharts
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  have Q := C.quantitativePower h hj hl A ha hp hd
    (hf.of_le (by norm_num)) (hi.of_le (by norm_num)) rate
  exact ⟨mix,gr,Q.based_classification Q (ProductCover.basis_of_model I)
    (ProductCover.basis_of_model I),iff⟩

end OneSided.AnosovSplitting
