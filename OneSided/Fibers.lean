module

public import OneSided.Subexponential
public import OneSided.FiberProducts

/-!
# Mixing from intrinsic distortion and cyclic source data
-/

@[expose] public section

namespace OneSided

variable {M : Type} {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)] [MetricSpace M]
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
