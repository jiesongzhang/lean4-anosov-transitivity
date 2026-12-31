module

public import OneSided.MalcevRepPoly
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Polynomial discrete primitives with parameters

Summation of a polynomial along one coordinate is again polynomial.
Subtraction of the lower-degree terms of the binomial expansion gives
an explicit induction, with no rational-coefficient representation.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_power (k : ℕ) :
    ∃ F : ℝ → ℝ, Poly F ∧ F 0 = 0 ∧ ∀ t, F (t+1) - F t = t^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hs (i : ℕ) : ∃ F : ℝ → ℝ, Poly F ∧ F 0 = 0 ∧
        (i < k → ∀ t, F (t+1) - F t = t^i) := by
      by_cases hi : i < k
      · obtain ⟨F,hp,hz,he⟩ := ih i hi
        exact ⟨F,hp,hz,fun _ => he⟩
      · exact ⟨fun _ => 0, Poly.const 0,rfl,fun h => (hi h).elim⟩
    choose F hp hz he using hs
    let c (i : ℕ) := ((k+1).choose i : ℝ)
    let Q (x : ℝ) := ∑ i ∈ range k, F i x * c i
    have hQ : Poly Q := Poly.sum (f := fun i x => F i x * c i) _ fun i _ =>
      (hp i).mul (Poly.const _)
    refine ⟨fun x => (x^(k+1) - Q x) * ((k:ℝ)+1)⁻¹,
      ((Poly.id.pow _).sub hQ).mul (Poly.const _), ?_, fun t => ?_⟩
    · simp [Q,hz]
    · have hdiff : Q (t+1) - Q t = ∑ i ∈ range k, t^i * c i := by
        unfold Q
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i hi => by rw [← sub_mul, he i (mem_range.mp hi)]
      have hpow : (t+1)^(k+1) = (Q (t+1) - Q t) + t^k * ((k:ℝ)+1) + t^(k+1) := by
        rw [add_pow, sum_range_succ, sum_range_succ,hdiff]
        simp [c]
      dsimp only
      rw [hpow, ← sub_mul]
      have hn : (k:ℝ)+1 ≠ 0 := by positivity
      rw [← div_eq_mul_inv,div_eq_iff hn]
      ring

inductive Separated : (E × ℝ → ℝ) → Prop
  | term {f : E → ℝ} (k : ℕ) : Poly f → Separated (fun z => f z.1 * z.2^k)
  | add {f g} : Separated f → Separated g → Separated (fun x => f x + g x)

theorem Separated.mul {f g : E × ℝ → ℝ} (hf : Separated f) (hg : Separated g) :
    Separated (fun x => f x * g x) := by
  induction hf with
  | add _ _ i j => simp only [add_mul]; exact i.add j
  | @term u k hu =>
    induction hg with
    | add _ _ i j => simp only [mul_add]; exact i.add j
    | @term v m hv =>
      convert Separated.term (k+m) (hu.mul hv) using 1
      funext z
      rw [pow_add]
      ring

theorem Poly.separated {f : E × ℝ → ℝ} (hf : Poly f) : Separated f := by
  induction hf with
  | const c =>
    simpa only [pow_zero,mul_one] using Separated.term 0 (Poly.const (E := E) c)
  | lin L =>
    have h1 := Separated.term 0 (Poly.lin (L.comp (ContinuousLinearMap.inl ℝ E ℝ)))
    have h2 := Separated.term 1 (Poly.const (E := E) (L (0,1)))
    convert h1.add h2 using 1
    funext z
    simp only [pow_zero,pow_one,mul_one, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    rw [show L (0,1) * z.2 = L (0,z.2) by simpa [mul_comm] using
      (L.map_smul z.2 (0,1)).symm]
    rw [← map_add]
    simp
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem Poly.discrete_primitive {f : E × ℝ → ℝ} (h : Poly f) :
    ∃ F : E × ℝ → ℝ, Poly F ∧ (∀ x, F (x,0) = 0) ∧
      ∀ x t, F (x,t+1) - F (x,t) = f (x,t) := by
  have hs := h.separated
  clear h
  induction hs with
  | @term p k hp =>
    obtain ⟨F,hF,hz,he⟩ := sum_power k
    exact ⟨fun z => p z.1 * F z.2, (hp.comp PMap.fst).mul (hF.comp PMap.snd),
      fun x => by simp [hz],fun x t => by simp only [← mul_sub,he]⟩
  | add _ _ i j =>
    obtain ⟨F,hF,hFz,hFe⟩ := i
    obtain ⟨G,hG,hGz,hGe⟩ := j
    exact ⟨_,hF.add hG,fun x => by simp [hFz,hGz],
      fun x t => by simp only [add_sub_add_comm,hFe,hGe]⟩

theorem Poly.slope {f : E × ℝ → ℝ} (h : Poly f) :
    ∃ p : E → ℝ, Poly p ∧ ∀ x, HasDerivAt (fun t => f (x,t)) (p x) 0 := by
  have hs := h.separated
  clear h
  induction hs with
  | @term q k hq =>
    exact ⟨fun x => q x * (k * (0:ℝ)^(k-1)), hq.mul (Poly.const _),
      fun x => (hasDerivAt_pow k (0:ℝ)).const_mul (q x)⟩
  | add _ _ i j =>
    obtain ⟨p,hp,h⟩ := i
    obtain ⟨q,hq,h'⟩ := j
    exact ⟨_,hp.add hq,fun x => (h x).add (h' x)⟩

end OneSided.MalcevRep
