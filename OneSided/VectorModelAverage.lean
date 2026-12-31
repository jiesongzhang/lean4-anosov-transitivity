module

public import OneSided.VectorModelCentral
public import OneSided.VectorModelAutomorphism

/-!
# Finite averages in a nilpotent group

In exponential coordinates an average is equivariant for every continuous
automorphism. In a central layer it takes products to products modulo the
preceding layer.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Filter Topology Subgroup

variable {G W ι : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G) [Fintype ι]

def mean (f : ι → G) : G :=
  P.Exp ((Fintype.card ι : ℝ)⁻¹ • ∑ i, P.Exp.symm (f i))

theorem mean_const [Nonempty ι] (g : G) : P.mean (fun _ : ι => g) = g := by
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity), Homeomorph.apply_symm_apply]

theorem mean_perm (f : ι → G) (e : ι ≃ ι) :
    P.mean (fun i => f (e i)) = P.mean f := by
  unfold mean
  rw [Equiv.sum_comp e (fun i => P.Exp.symm (f i))]

variable [FiniteDimensional ℝ W]

theorem mean_map (F : G ≃ₜ* G) (f : ι → G) :
    P.mean (fun i => F (f i)) = F (P.mean f) := by
  let _ := P.lieRing
  let _ := P.lieAlgebra
  let A := P.toExponential.linear F
  have he (x : W) : P.Exp (A x) = F (P.Exp x) := P.toExponential.exp_linear F x
  have hl (g : G) : A (P.Exp.symm g) = P.Exp.symm (F g) := P.toExponential.linear_log F g
  unfold mean
  rw [← he, map_smul A, map_sum]
  simp only [hl]

theorem mean_center {n : ℕ} {f : ι → G} (h : ∀ i, f i ∈ centerStep G n) :
    P.mean f ∈ centerStep G n := by
  rw [mean, P.mem_centerStep]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [← P.mem_centerStep, Homeomorph.apply_symm_apply]
  exact h i

theorem mean_mul {n : ℕ} {f g : ι → G} (_hf : ∀ i, f i ∈ centerStep G (n+1))
    (hg : ∀ i, g i ∈ centerStep G (n+1)) :
    cp G n (P.mean (fun i => f i * g i)) = cp G n (P.mean f) * cp G n (P.mean g) := by
  have he (i : ι) : P.Exp.symm (f i * g i) - (P.Exp.symm (f i) + P.Exp.symm (g i)) ∈
      P.centralSpace n := by
    apply (P.linearCosets n _ _).mp
    rw [Homeomorph.apply_symm_apply, P.central_add n (P.linearCosets n),
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [← P.mem_centerStep, Homeomorph.apply_symm_apply]
    exact hg i
  have hy := P.mean_center hg
  unfold mean at hy ⊢
  rw [P.mem_centerStep] at hy
  rw [← map_mul, ← P.central_add n (P.linearCosets n) _ _ hy, P.linearCosets n,
    ← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => he i))

end OneSided.LogCoordinates.GroupChart
