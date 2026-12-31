module

public import OneSided.JordanPlane

/-!
# Iterates and distortion of the stable block

In an orthonormal basis the n-th iterate has scalar factor r^n and
shear parameter n/r. Its quasiconformal distortion lies between
1 + (n/r)^2 and (1 + n/r)^2.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan

variable {r : ℝ} (hr : 0 < r)

def step := block hr r⁻¹

theorem step_apply (x : Plane) :
    step hr x = vec (r * x 0 + x 1) (r * x 1) := by
  rw [step,block_apply]
  apply plane_ext <;> simp [mul_add,hr.ne']

def power (n : ℕ) := block (pow_pos hr n) ((n:ℝ) / r)

theorem power_apply (n : ℕ) (x : Plane) :
    power hr n x = (r ^ n) • vec (x 0 + (n:ℝ) / r * x 1) (x 1) := rfl

theorem power_zero (x : Plane) : power hr 0 x = x := by
  rw [power_apply]
  apply plane_ext <;> simp

theorem power_succ (n : ℕ) (x : Plane) :
    power hr (n+1) x = step hr (power hr n x) := by
  rw [step_apply,power_apply,power_apply]
  apply plane_ext <;> simp [pow_succ] <;> field_simp; ring

theorem iterate_step (n : ℕ) (x : Plane) : (step hr)^[n] x = power hr n x := by
  induction n with
  | zero => exact (power_zero hr x).symm
  | succ n ih => rw [Function.iterate_succ_apply',ih,power_succ]

theorem distortion_power (n : ℕ) :
    1 + ((n:ℝ)/r)^2 ≤ distortion (power hr n) ∧
    distortion (power hr n) ≤ (1+(n:ℝ)/r)^2 := by
  simpa only [power,abs_of_nonneg (show 0 ≤ (n:ℝ)/r by positivity)] using
    distortion_block (pow_pos hr n) ((n:ℝ)/r)

theorem upper_power (n : ℕ) : distortion (power hr n) ≤ (1+r⁻¹)^2 * (1 + (n:ℝ))^2 := by
  refine (distortion_power hr n).2.trans ?_
  rw [← mul_pow,div_eq_mul_inv]
  gcongr
  nlinarith [inv_pos.mpr hr,Nat.cast_nonneg (α := ℝ) n]

variable {M : Type} {g : M → M}

theorem segment_step (n : ℕ) (x : M) :
    segment g (fun _ => step hr) n x = power hr n := by
  induction n with
  | zero =>
    apply ContinuousLinearEquiv.ext
    funext v
    exact (power_zero hr v).symm
  | succ n ih =>
    rw [segment,ih]
    apply ContinuousLinearEquiv.ext
    funext v
    exact (power_succ hr n v).symm

variable [MetricSpace M] (hg : Continuous g)

def cocycle : Cocycle g Plane where
  step _ := step hr
  continuous := hg
  regular n := by simp only [segment_step]; exact continuous_const

variable [CompactSpace M] [Nonempty M]

theorem max_distortion (n : ℕ) :
    (cocycle hr hg).Ks n = distortion (power hr n) := by
  obtain ⟨x,hx⟩ := (cocycle hr hg).Ks_attained n
  rw [hx]
  simp only [cocycle,segment_step]

theorem quadratic (h : r < 1) (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 ≤ (cocycle hr hg).Ks n ∧
    (cocycle hr hg).Ks n ≤ (2/r)^2 * (n:ℝ)^2 := by
  rw [max_distortion]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  constructor
  · refine le_trans ?_ (distortion_power hr n).1
    refine le_add_of_nonneg_of_le zero_le_one ?_
    gcongr
    exact (le_div_iff₀ hr).mpr (by nlinarith)
  · refine (distortion_power hr n).2.trans ?_
    rw [← mul_pow]
    gcongr
    field_simp
    linarith

theorem equation11 : (cocycle hr hg).Equation11 := by
  apply (cocycle hr hg).equation11_of_polynomial 2 (sq_nonneg (1+r⁻¹))
  intro n x
  simp only [cocycle,segment_step]
  exact upper_power hr n

theorem unbounded (h : r < 1) : ¬ BddAbove (Set.range (cocycle hr hg).Ks) := by
  rintro ⟨b,hb⟩
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have hu := (quadratic hr hg h (n+1) (by omega)).1.trans (hb (Set.mem_range_self _))
  rw [Nat.cast_add,Nat.cast_one] at hu
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end OneSided.Jordan
