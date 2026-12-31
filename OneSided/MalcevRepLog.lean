module

public import OneSided.MalcevRepPowers

/-!
# Logarithm and exponential of a triangular group

The logarithm of x is the velocity at zero of its polynomial powers.
The difference formula for powers shows that this logarithm is itself
triangular, so it has a polynomial inverse.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep.RealLaw
open Function

variable {n : ℕ} (M : RealLaw n)

def log (x : Vec n) : Vec n := fun i => deriv (fun t => M.pow x t i) 0

theorem log_deriv (x : Vec n) (i : Fin n) :
    HasDerivAt (fun t => M.pow x t i) (M.log x i) 0 := by
  obtain ⟨_,_,h⟩ := (M.powering.poly.coord i).slope
  exact (h x).differentiableAt.hasDerivAt

theorem log_poly : PMap M.log := by
  apply PMap.vec
  intro i
  obtain ⟨p,hp,h⟩ := (M.powering.poly.coord i).slope
  have he : (fun x => M.log x i) = p := funext fun x => (M.log_deriv x i).unique (h x)
  rwa [he]

@[simp] theorem log_zero : M.log 0 = 0 := by
  funext i
  simp [log,M.pow_origin]

theorem log_tri : Tri M.log := by
  intro i x y h
  have hd : HasDerivAt (fun t => M.pow x t i - M.pow y t i)
      (M.log x i - M.log y i) 0 := (M.log_deriv x i).sub (M.log_deriv y i)
  simp only [M.power_difference i x y h] at hd
  have he := hd.unique ((hasDerivAt_id 0).mul_const (x i-y i))
  rw [one_mul] at he
  linear_combination he

theorem log_pow (x : Vec n) (s : ℝ) : M.log (M.pow x s) = s • M.log x := by
  funext i
  have ht : HasDerivAt (fun t => t*s) s 0 := by simpa using (hasDerivAt_id 0).mul_const s
  have h := M.log_deriv x i
  have hs : HasDerivAt (fun t => M.pow x t i) (M.log x i) (0*s) := by rwa [zero_mul]
  have he := hs.comp 0 ht
  have hd := M.log_deriv (M.pow x s) i
  simp only [M.pow_pow] at hd
  exact (hd.unique he).trans (mul_comm _ _)

def exp := Classical.choose (M.log_tri.polynomial_inverse M.log_poly)

theorem exp_poly : PMap M.exp :=
  (Classical.choose_spec (M.log_tri.polynomial_inverse M.log_poly)).1

@[simp] theorem exp_log (x : Vec n) : M.exp (M.log x) = x :=
  (Classical.choose_spec (M.log_tri.polynomial_inverse M.log_poly)).2.1 x

@[simp] theorem log_exp (x : Vec n) : M.log (M.exp x) = x :=
  (Classical.choose_spec (M.log_tri.polynomial_inverse M.log_poly)).2.2 x

@[simp] theorem exp_zero : M.exp 0 = 0 := by
  simpa only [M.log_zero] using M.exp_log 0

theorem exp_smul (x : Vec n) (s : ℝ) : M.exp (s • x) = M.pow (M.exp x) s := by
  apply M.log_tri.injective
  rw [M.log_exp,M.log_pow,M.log_exp]

theorem line (x : Vec n) (s t : ℝ) :
    M.exp ((s+t) • x) = M.op (M.exp (s • x), M.exp (t • x)) := by
  rw [M.exp_smul,M.exp_smul,M.exp_smul,M.pow_add]

end OneSided.MalcevRep.RealLaw
