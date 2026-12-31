module

public import OneSided.SpectrumBridgeStability

/-!
# Passing logarithmic model coordinates to a power

We enumerate all roots of the new characteristic polynomial with their
multiplicities, including collisions. To descend rigidity it suffices
that every old root to the given power occurs somewhere on the new list.
-/

@[expose] public section

open Function MeasureTheory Matrix Module

namespace OneSided.SpectrumBridge

variable {d : ℕ} {σ : Fin d → ℂ}

namespace RealAction

theorem roots_list (A : RealAction d) : ∃ τ : Fin d → ℂ, A.Roots τ := by
  let m := A.matrix.charpoly.roots
  have h : m.toList.length = d := by
    unfold m
    rw [Multiset.length_toList,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  change ∃ τ : Fin d → ℂ, m = Finset.univ.val.map τ
  rw [← h]
  exact ⟨m.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem mem_roots (A : RealAction d) (h : A.Roots σ) (z : ℂ) :
    Module.End.HasEigenvalue A.matrix.toLin' z ↔ ∃ i, σ i = z := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin',
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    show A.matrix.charpoly.roots = _ from h,Multiset.mem_map]
  simp

theorem power_matrix (A : RealAction d) (n : ℕ) :
    ∃ B : RealAction d, (⇑B) = (⇑A)^[n] ∧ B.matrix = A.matrix ^ n := by
  induction n with
  | zero =>
    refine ⟨ContinuousLinearEquiv.refl ℝ _,rfl,?_⟩
    change Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' LinearMap.id) = _
    rw [LinearMap.toMatrix'_id,map_one,pow_zero]
  | succ n ih =>
    obtain ⟨B,hB,he⟩ := ih
    refine ⟨A.trans B,by rw [iterate_succ,← hB]; rfl,?_⟩
    change Complex.ofRealHom.mapMatrix (LinearMap.toMatrix'
      ((B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))) = _
    rw [LinearMap.toMatrix'_comp,map_mul,pow_succ,← he]
    rfl

theorem power_roots (A : RealAction d) (h : A.Roots σ) (n : ℕ) :
    ∃ (B : RealAction d) (τ : Fin d → ℂ), (⇑B) = (⇑A)^[n] ∧
      B.Roots τ ∧ ∀ i, ∃ j, τ j = σ i ^ n := by
  obtain ⟨B,hB,he⟩ := A.power_matrix n
  obtain ⟨τ,hτ⟩ := B.roots_list
  refine ⟨B,τ,hB,hτ,fun i => (B.mem_roots hτ _).mp ?_⟩
  rw [he,Matrix.toLin'_pow]
  obtain ⟨v,hv⟩ := (A.eigenvalue h i).exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (hv.pow_apply _),hv.2⟩

end RealAction

variable {S : Type*} [Group S] [MetricSpace S] [MeasurableSpace S]
    {L : S ≃* S} {μ : Measure S} (J : LogChart L μ σ)

include J in
theorem LogChart.iterate (n : ℕ) :
    ∃ (B : S ≃* S) (τ : Fin d → ℂ), (⇑B) = (⇑L)^[n] ∧ Nonempty (LogChart B μ τ) ∧
      ∀ i, ∃ j, τ j = σ i ^ n := by
  obtain ⟨A,τ,hA,hτ,he⟩ := J.A.power_roots J.roots n
  let B : S ≃* S := {
    toEquiv := Equiv.ofBijective _ (L.bijective.iterate n)
    map_mul' := iterate_map_mul L n
  }
  have hl : Semiconj J.Exp A B := by
    rw [hA]
    exact J.linearizes.iterate_right n
  exact ⟨B,τ,rfl,⟨{
    A := A
    roots := hτ
    Exp := J.Exp
    powers := J.powers
    linearizes := hl
    vol := J.vol
    haar := J.haar
    volume := J.volume
  }⟩,he⟩

/-- A strictly contracting circle for a positive power descends
to the original spectrum. -/
theorem descend_circle {n : ℕ} (hn : 0 < n) {τ : Fin d → ℂ}
    (h : ∀ i, ∃ j, τ j = σ i ^ n)
    (ht : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖τ i‖ = r) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖σ i‖ = r := by
  obtain ⟨r,hr,hr',he⟩ := ht
  refine ⟨r ^ ((n : ℝ)⁻¹),by positivity,Real.rpow_lt_one hr.le hr' (by positivity),fun i => ?_⟩
  obtain ⟨j,hj⟩ := h i
  rw [← he j,hj,norm_pow,Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']

end OneSided.SpectrumBridge
