module

public import OneSided.MalcevRepCube
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unit Jacobian of triangular coordinate changes

In integral Malcev coordinates a triangular map adds a function of
the earlier entries to each entry. Its derivative therefore has ones
on the diagonal and zeros above, so every smooth triangular bijection
preserves Lebesgue measure.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep.Tri
open Function Set MeasureTheory

variable {n : ℕ} {f : Vec n → Vec n} (h : Tri f)

include h

theorem shift (x : Vec n) {i j : Fin n} (hij : i ≤ j) (t : ℝ) :
    f (x + t • (Pi.single j (1:ℝ) : Vec n)) i = f x i + t * (Pi.single j (1:ℝ) : Vec n) i := by
  have hb : Before i (x + t • (Pi.single j (1:ℝ) : Vec n)) x := by
    intro k hk
    simp [(hk.trans_le hij).ne]
  have he := h i _ _ hb
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  linarith

theorem partial_entry {x : Vec n} (hd : DifferentiableAt ℝ f x)
    {i j : Fin n} (hij : i ≤ j) :
    fderiv ℝ f x (Pi.single j 1) i = (Pi.single j (1:ℝ) : Vec n) i := by
  let e : Vec n := Pi.single j 1
  let l : ℝ → Vec n := fun t => x + t • e
  have hl : HasDerivAt l e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have hx : HasFDerivAt f (fderiv ℝ f x) (l 0) := by
    simpa [l] using hd.hasFDerivAt
  have hi := hasDerivAt_pi.mp (hx.comp_hasDerivAt _ hl) i
  have he : (fun t => (f ∘ l) t i) = (fun t => f x i + t * e i) :=
    funext (h.shift x hij)
  rw [he] at hi
  exact hi.unique (by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (e i)).const_add (f x i))

theorem det {x : Vec n} (hd : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).det = 1 := by
  let L := (fderiv ℝ f x).toLinearMap
  let A := LinearMap.toMatrix' L
  have he {i j : Fin n} (hij : i ≤ j) : A i j = (Pi.single j (1:ℝ) : Vec n) i :=
    (LinearMap.toMatrix'_apply L i j).trans (h.partial_entry hd hij)
  have hl : A.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    rw [he hlt.le,Pi.single_eq_of_ne hlt.ne]
  change LinearMap.det L = 1
  rw [← LinearMap.det_toMatrix',A.det_of_isLowerTriangular hl]
  exact Finset.prod_eq_one fun i _ => (he le_rfl).trans (Pi.single_eq_same _ _)

theorem volume_image (hd : Differentiable ℝ f) {s : Set (Vec n)} (hs : MeasurableSet s) :
    volume (f '' s) = volume s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image (f' := fderiv ℝ f) volume hs
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) h.injective.injOn]
  simp [fun x => h.det (hd x)]

theorem measurePreserving (hd : Differentiable ℝ f) (hsurj : Surjective f) :
    MeasurePreserving f := by
  refine ⟨hd.continuous.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hd.continuous.measurable hs,
    ← h.volume_image hd (hs.preimage hd.continuous.measurable), image_preimage_eq s hsurj]

end OneSided.MalcevRep.Tri
