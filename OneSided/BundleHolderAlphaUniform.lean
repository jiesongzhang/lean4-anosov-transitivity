module

public import OneSided.BundleHolderAlphaDerivative
public import OneSided.BundleHolderChoice

/-!
# Uniform Hölder bound for the transport error

As a majorant increases we decrease the exponent to its reciprocal.
On distances at most one this also weakens the estimate, allowing
compactness to supply one exponent and one constant for all pairs.
-/

@[expose] public section
open Manifold Bundle Filter Topology
open scoped ContDiff
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] {g : M → M}

theorem uniform_carry_holder (C : LocalChoice (domain I)) (hg : COneHolder I g) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ ∀ x y, dist x y < δ →
      dist (g x) (g y) ≤ K * dist x y ∧
      ‖carry I (C.c x) x y‖ ≤ K ∧
      ∀ v : TangentSpace I x, ‖mfderiv I I g y (carry I (C.c x) x y v) -
        carry I (C.c (g x)) (g x) (g y) (mfderiv I I g x v)‖ ≤ K * dist x y ^ K⁻¹ * ‖v‖ := by
  let P (a b x y : M) (K : ℝ) := 1 ≤ K ∧ dist x y ≤ 1 ∧
    dist (g x) (g y) ≤ K * dist x y ∧ ‖carry I a x y‖ ≤ K ∧
    ∀ v : TangentSpace I x, ‖mfderiv I I g y (carry I a x y v) -
        carry I b (g x) (g y) (mfderiv I I g x v)‖ ≤ K * dist x y ^ K⁻¹ * ‖v‖
  have hm (a b x y : M) : Monotone (P a b x y) := by
    rintro K L h ⟨hK,he,hl,hc,hd⟩
    have hk := zero_lt_one.trans_le hK
    have hu := rpow_mono_small dist_nonneg he (inv_pos.mpr (hk.trans_le h)) (inv_anti₀ hk h)
    exact ⟨hK.trans h,he,hl.trans (by gcongr),hc.trans h,fun v =>
      (hd v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul h hu (by positivity) (hk.trans_le h).le) (norm_nonneg _))⟩
  suffices H : ∀ p a b : M, p ∈ domain I a → g p ∈ domain I b →
      ∃ K : ℝ, ∀ᶠ t : M × M in 𝓝 (p,p), P a b t.1 t.2 K by
    obtain ⟨K,δ,hK,hδ,h⟩ := C.uniform_pair hg.c1.continuous P hm H
    exact ⟨K,δ,hK,hδ,fun x y hxy => (h x y hxy).2.2⟩
  intro p a b ha hb
  obtain ⟨A,_,hl⟩ := manifold_lip (hg.c1 p)
  obtain ⟨B,_,hc⟩ := carry_bound ha
  obtain ⟨D,α,_,hα,_,hd⟩ := carry_defect_holder hg ha hb
  let K := max (max A B) (max D (max 1 α⁻¹))
  have hA : A ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hB : B ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hD : D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hα' : α⁻¹ ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hk := zero_lt_one.trans_le hK
  have hβ : K⁻¹ ≤ α := by simpa using inv_anti₀ (inv_pos.mpr hα) hα'
  have he : ∀ᶠ t : M × M in 𝓝 (p,p), dist t.1 t.2 ≤ 1 :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually (eventually_le_nhds (by simp))
  refine ⟨K,?_⟩
  filter_upwards [hl,hc,hd,he] with t hl' hc' hd' he'
  have hu := rpow_mono_small dist_nonneg he' (inv_pos.mpr hk) hβ
  exact ⟨hK,he',hl'.trans (by gcongr),hc'.trans hB,fun v =>
    (hd' v).trans (mul_le_mul_of_nonneg_right (mul_le_mul hD hu (by positivity) hk.le)
      (norm_nonneg _))⟩

end OneSided.BundleHolder
