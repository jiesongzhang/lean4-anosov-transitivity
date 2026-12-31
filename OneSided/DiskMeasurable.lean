module

public import OneSided.CutoffEnergy
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Measurability for moving frames

For each fixed vector the derivative is a limit of measurable difference
quotients. Evaluation on a finite basis recovers the whole operator. This
allows the choice of orthonormal frames to be merely Borel, even on a
leaf with no continuous global frame.
-/

@[expose] public section

open Set Topology Filter Metric MeasureTheory Function

namespace OneSided

variable {α : Type} [MeasurableSpace α]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Pointwise measurability of a family of functions, all differentiable
at zero, implies operator-valued measurability of their derivatives. -/
theorem measurable_derivative_family {f : α → E → F} {T : α → E →L[ℝ] F}
    (hf : ∀ v, Measurable (fun a => f a v))
    (hd : ∀ a, HasFDerivAt (f a) (T a) 0) : Measurable T := by
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  let : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper ℝ _
  let b := Module.finBasis ℝ E
  let eval (L : E →L[ℝ] F) (i : Fin (Module.finrank ℝ E)) := L (b i)
  have hc : Continuous eval := continuous_pi fun i => continuous_id.clm_apply continuous_const
  have hi : Injective eval := by
    intro L M he
    have h : L.toLinearMap = M.toLinearMap := b.ext fun i => congrFun he i
    ext z
    exact DFunLike.congr_fun h z
  apply (hc.measurableEmbedding hi).measurable_comp_iff.mp
  apply Measurable.of_eval
  intro i
  let g (n : ℕ) (a : α) := (n : ℝ) • (f a (0 + (n : ℝ)⁻¹ • b i) - f a 0)
  have hm (n) : Measurable (g n) := ((hf _).sub (hf 0)).const_smul _
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro a
  have ht : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (hd a).lim (b i) ht

omit [MeasurableSpace F] [BorelSpace F] in
private theorem measurable_symm_family (T : α → E ≃L[ℝ] E)
    (hT : Measurable (fun a => (T a).toContinuousLinearMap)) :
    Measurable (fun a => (T a).symm.toContinuousLinearMap) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let t (a : α) := (T a).toContinuousLinearMap
  have hc : ContinuousOn Ring.inverse (range t) := by
    rintro _ ⟨a,rfl⟩
    exact (NormedRing.inverse_continuousAt (T a).toUnit).continuousWithinAt
  have hm : Measurable (fun a => (⟨t a, mem_range_self a⟩ : range t)) := hT.subtype_mk
  have hi := (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp hm
  have he : (fun a => (T a).symm.toContinuousLinearMap) =
      (range t).domRestrict Ring.inverse ∘ (fun a => (⟨t a, mem_range_self a⟩ : range t)) := by
    funext a
    exact (Ring.inverse_unit (T a).toUnit).symm
  exact he.symm ▸ hi

private theorem measurable_prod_real {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {g : X × Y → ℝ} (hg : Continuous g) {A : α → X} {B : α → Y}
    (h₁ : Measurable A) (h₂ : Measurable B) :
    Measurable (fun a => g (A a,B a)) :=
  hg.measurable.comp (h₁.prodMk h₂)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
private theorem measurable_cost_family (L : F →L[ℝ] E)
    {A : α → E →L[ℝ] ℝ} {B : α → E →L[ℝ] E} (h₁ : Measurable A) (h₂ : Measurable B) :
    Measurable fun a => ‖((A a).comp (B a)).comp L‖ := by
  let : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  let : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hc : Continuous (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
      ‖(p.1.comp p.2).comp L‖) :=
    ((continuous_fst.clm_comp continuous_snd).clm_comp continuous_const).norm
  exact measurable_prod_real hc h₁ h₂

namespace SmoothDisk

variable {S Y : Type} [MetricSpace S] [MetricSpace Y] [MeasurableSpace S]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {d : ℕ} {x : S} {r : ℝ} {g : S → Y}
  (P : SmoothDisk d V x r g)

/-- The branch norm is computed at the source point. Measurability
uses no selection from the fibers of the disk map. -/
theorem measurable_branch
    (hχ : ∀ z, Measurable (fun u : closedBall x r => P.χ (P.src u.val z)))
    (hg : ∀ z, Measurable (fun u : closedBall x r =>
      P.dst (g u.val) (g (P.src u.val z)))) :
    Measurable fun u : closedBall x r => P.branchNorm u.val := by
  have h₁ := measurable_derivative_family (f := fun u : closedBall x r => P.χ ∘ P.src u.val)
    (T := fun u => P.grad u.val) hχ (fun u => (P.smooth u u.property).hasFDerivAt)
  have h₂ := measurable_derivative_family
    (f := fun u : closedBall x r => P.dst (g u.val) ∘ g ∘ P.src u.val)
    (T := fun u => (P.T u.val).toContinuousLinearMap) hg
    (fun u => (P.deriv u u.property).hasFDerivAt)
  have h₃ := measurable_symm_family (fun u : closedBall x r => P.T u.val) h₂
  exact measurable_cost_family P.frame.toContinuousLinearMap h₁ h₃


/-- A useful criterion when the moving chart maps have been extended by
arbitrary Borel values outside their open domains. -/
theorem measurable_branch_of_maps [MeasurableSpace Y]
    (hχ : Measurable P.χ) (hg : Measurable g)
    (hs : ∀ z, Measurable fun u : closedBall x r => P.src u.val z)
    (ht : Measurable fun p : Y × Y => P.dst p.1 p.2) :
    Measurable fun u : closedBall x r => P.branchNorm u.val :=
  P.measurable_branch (fun z => hχ.comp (hs z)) (fun z =>
    ht.comp ((hg.comp measurable_subtype_coe).prodMk (hg.comp (hs z))))

end SmoothDisk
end OneSided
