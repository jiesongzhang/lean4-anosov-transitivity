module

public import OneSided.Subexponential

/-!
# One-sided distortion on varying fibers

The product over an orbit segment maps the starting fiber to the ending
fiber. Its condition number is defined before choosing any coordinates.
Pointwise isometric identifications with a fixed normed space preserve
both operator norms, the fixed-time supremum and the running maximum.
No continuity or measurability of these identifications is used.
-/

@[expose] public section

open Function Set Filter
open scoped Topology

namespace OneSided

variable {M : Type} {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)]

namespace FiberCocycle

/-- First take the step at the starting point, then the remaining steps
beginning at its image. This order also identifies the target fiber
definitionally with the fiber over the appropriate iterate. -/
def along (g : M → M) (A : ∀ x, V x ≃L[ℝ] V (g x)) :
    ∀ n : ℕ, ∀ x : M, V x ≃L[ℝ] V (g^[n] x)
  | 0, x => ContinuousLinearEquiv.refl ℝ (V x)
  | n+1, x => (A x).trans (along g A n (g x))

/-- Condition number for a map between different fibers. -/
noncomputable def condition {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) : ℝ :=
  ‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖

end FiberCocycle

variable [MetricSpace M]

/-- The cocycle on the given normed fibers. Continuity concerns only
the map on the base and the intrinsic scalar distortion functions. -/
structure FiberCocycle (g : M → M) (V : M → Type) [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace ℝ (V x)] where
  step : ∀ x, V x ≃L[ℝ] V (g x)
  continuous : Continuous g
  regular : ∀ n, Continuous fun x => FiberCocycle.condition (FiberCocycle.along g step n x)

namespace FiberCocycle

variable {g : M → M} (C : FiberCocycle g V)

/-- The fiberwise product along the orbit segment of length n. -/
def product (n : ℕ) (x : M) : V x ≃L[ℝ] V (g^[n] x) := along g C.step n x

noncomputable def Ks (n : ℕ) : ℝ := ⨆ x, condition (C.product n x)

noncomputable def envelope (n : ℕ) : ℝ :=
  sSup (range fun p : Fin (n+1) × M => condition (C.product p.1.val p.2))

/-- Equation (1.1) expressed intrinsically. -/
def Equation11 : Prop :=
  Tendsto (fun n : ℕ => Real.log (C.Ks n) / (n : ℝ)) atTop (𝓝 0)

/-- At each finite horizon the running maximum comes from one time.
This argument works before choosing a model fiber. -/
theorem envelope_eq_Ks [CompactSpace M] [Nonempty M] (n : ℕ) :
    ∃ i ≤ n, C.envelope n = C.Ks i := by
  let D := fun p : Fin (n+1) × M => condition (C.product p.1.val p.2)
  have hc : IsCompact (range D) :=
    isCompact_range (continuous_prod_of_discrete_left.mpr (fun i => C.regular i.val))
  obtain ⟨⟨i,x⟩,hx⟩ := hc.sSup_mem (range_nonempty D)
  refine ⟨i.val, Nat.le_of_lt_succ i.isLt, le_antisymm ?_ ?_⟩
  · change sSup (range D) ≤ _
    rw [← hx]
    exact le_ciSup (f := fun y => condition (C.product i.val y))
      (isCompact_range (C.regular i.val)).bddAbove x
  · exact ciSup_le fun y => le_csSup hc.bddAbove (mem_range_self (f := D) (i,y))

theorem subexp_of_eq11 [CompactSpace M] [Nonempty M] (h : C.Equation11) :
    Subexp C.envelope :=
  (Subexp.of_tendsto_zero h).envelope C.envelope_eq_Ks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Coordinates

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Express a map in the two endpoint frames. -/
def inFrames (P : X ≃ₗᵢ[ℝ] E) (Q : Y ≃ₗᵢ[ℝ] E) (A : X ≃L[ℝ] Y) : E ≃L[ℝ] E :=
  (P.symm.toContinuousLinearEquiv.trans A).trans Q.toContinuousLinearEquiv

theorem inFrames_norm (P : X ≃ₗᵢ[ℝ] E) (Q : Y ≃ₗᵢ[ℝ] E) (A : X ≃L[ℝ] Y) :
    ‖(inFrames P Q A).toContinuousLinearMap‖ = ‖A.toContinuousLinearMap‖ := by
  change ‖(Q : Y →L[ℝ] E).comp (A.toContinuousLinearMap.comp (P.symm : E →L[ℝ] X))‖ = _
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem inFrames_distortion (P : X ≃ₗᵢ[ℝ] E) (Q : Y ≃ₗᵢ[ℝ] E) (A : X ≃L[ℝ] Y) :
    distortion (inFrames P Q A) = condition A := by
  unfold distortion condition
  rw [inFrames_norm, show (inFrames P Q A).symm = inFrames Q P A.symm by rfl, inFrames_norm]

end Coordinates

variable (J : ∀ x, V x ≃ₗᵢ[ℝ] E)

/-- Cancellation of the changes of coordinates at all interior points. -/
private theorem segment_inFrames (n : ℕ) (x : M) :
    segment g (fun y => inFrames (J y) (J (g y)) (C.step y)) n x =
      inFrames (J x) (J (g^[n] x)) (C.product n x) := by
  induction n generalizing x with
  | zero =>
    ext v
    exact ((J x).apply_symm_apply v).symm
  | succ n ih =>
    let F := fun y => inFrames (J y) (J (g y)) (C.step y)
    have hs : segment g F (n+1) x = (F x).trans (segment g F n (g x)) := by
      rw [Nat.add_comm n 1, segment_add]
      rfl
    change segment g F (n+1) x = _
    rw [hs, show segment g F n (g x) = _ from ih (g x)]
    ext v
    change J (g^[n] (g x)) (C.product n (g x)
      ((J (g x)).symm (J (g x) (C.step x ((J x).symm v))))) =
      J (g^[n] (g x)) (C.product n (g x) (C.step x ((J x).symm v)))
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- The fixed-model cocycle for an arbitrary choice of isometric frames. -/
def framed : Cocycle g E where
  step x := inFrames (J x) (J (g x)) (C.step x)
  continuous := C.continuous
  regular n := by
    simp only [C.segment_inFrames J, inFrames_distortion]
    exact C.regular n

theorem framed_segment (n : ℕ) (x : M) :
    segment g (C.framed J).step n x = inFrames (J x) (J (g^[n] x)) (C.product n x) :=
  C.segment_inFrames J n x

theorem framed_distortion (n : ℕ) (x : M) :
    distortion (segment g (C.framed J).step n x) = condition (C.product n x) := by
  rw [C.framed_segment J, inFrames_distortion]

theorem framed_Ks (n : ℕ) : (C.framed J).Ks n = C.Ks n := by
  simp only [Cocycle.Ks, Ks, C.framed_distortion]

theorem framed_envelope (n : ℕ) : (C.framed J).envelope n = C.envelope n := by
  simp only [Cocycle.envelope, Cocycle.values, envelope, C.framed_distortion]

theorem framed_equation11 : (C.framed J).Equation11 ↔ C.Equation11 := by
  simp only [Cocycle.Equation11, Equation11, C.framed_Ks]

end FiberCocycle

variable [CompactSpace M] [ConnectedSpace M] {f : M ≃ₜ M}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : FiberCocycle (⇑f) V) (J : ∀ x, V x ≃ₗᵢ[ℝ] E)

/-- A coordinate-free version. The geometric inputs refer directly to
the intrinsic running maximum. There is no choice of model fiber. -/
theorem mixing_of_intrinsic_eq11 {d N : ℕ} (hN : 0 < N) (s : Spectral (power f N))
    (leaves : LeafGeometry (power f N) d (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Mixing f :=
  mixing_of_iterate hN (mixing_of_subexp s leaves ((C.subexp_of_eq11 h).iterate N))

theorem transitive_of_intrinsic_eq11 {d N : ℕ} (hN : 0 < N) (s : Spectral (power f N))
    (leaves : LeafGeometry (power f N) d (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Transitive f :=
  (mixing_of_intrinsic_eq11 C hN s leaves h).transitive

/-- Use the intrinsic growth hypothesis with geometric data in any
isometric frames. -/
theorem mixing_of_fiber_eq11 (geometry : GeometricInputs (C.framed J))
    (h : C.Equation11) : Mixing f :=
  mixing_of_eq11 _ geometry ((C.framed_equation11 J).mpr h)

theorem transitive_of_fiber_eq11 (geometry : GeometricInputs (C.framed J))
    (h : C.Equation11) : Transitive f :=
  (mixing_of_fiber_eq11 C J geometry h).transitive

end OneSided
