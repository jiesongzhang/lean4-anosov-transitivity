module

public import OneSided.UnstableRegularCompact
public import OneSided.UnstableRegularOperator

/-!
# Normalizing the projection onto a moving subspace

The complementary kernel of the original projection may be rough.
Replacing it by a fixed complement near a chosen center expresses
the difference of the new projections in terms of the off-diagonal
part of the old projection.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
open ContinuousLinearMap

def graphChange (C P : (W →L[ℝ] W)) := C*P + (1-C)*(1-P)
def normalize (C P : (W →L[ℝ] W)) := (graphChange C P).inverse * C

structure Graph (C P F : (W →L[ℝ] W)) : Prop where
  image : P*F = F
  fixed : F*P = P
  base : C*F = C
  kernel : F*C = F

theorem graph_identity {C P : (W →L[ℝ] W)} (hC : C*C = C) (hP : P*P = P)
    (h : (graphChange C P).IsInvertible) :
    Graph C P (normalize C P) := by
  let K := graphChange C P
  let F := normalize C P
  have a : K*P = C*P := by simp [K,graphChange,add_mul,mul_assoc,sub_mul,hP]
  have b : C*K = C*P := by simp [K,graphChange,mul_add,← mul_assoc,mul_sub,hC]
  have kl : K.inverse*K = 1 := h.inverse_comp_self
  have kr : K*K.inverse = 1 := h.self_comp_inverse
  have kf : K*F = C := by
    change K*(K.inverse*C) = C
    rw [← mul_assoc,kr,one_mul]
  have c : C*P*F = C := by rw [← b,mul_assoc,kf,hC]
  have d : P*F = F := by
    have eq : K*(P*F) = K*F := by rw [← mul_assoc,a,c,kf]
    have e := congrArg (fun z => K.inverse*z) eq
    simpa only [← mul_assoc,kl,one_mul] using e
  refine ⟨d,?_,by rw [mul_assoc,d] at c; exact c,?_⟩
  · change K.inverse*C*P = P
    rw [mul_assoc,← a,← mul_assoc,kl,one_mul]
  · change K.inverse*C*C = K.inverse*C
    rw [mul_assoc,hC]

theorem Graph.idempotent {C P F : (W →L[ℝ] W)} (h : Graph C P F) : F*F = F := by
  calc
    F*F = F*C*F := by rw [h.kernel]
    _ = F := by rw [mul_assoc,h.base,h.kernel]

theorem Graph.difference {C P Q F G : (W →L[ℝ] W)} (h : Graph C P F) (k : Graph C Q G) :
    F-G = sandwich (1-G) F ((1-Q)*P) := by
  have hg : G*F = G := by
    calc
      G*F = G*C*F := by rw [k.kernel]
      _ = G := by rw [mul_assoc,h.base,k.kernel]
  have hp : (1-G)*(1-Q) = 1-G := by rw [mul_sub,mul_one,sub_mul,one_mul,k.fixed,sub_self,sub_zero]
  change F-G = (1-G)*((1-Q)*P*F)
  rw [mul_assoc (1-Q),h.image,← mul_assoc,hp,sub_mul,one_mul,hg]

variable [CompleteSpace W] {Q : W → (W →L[ℝ] W)} {x : W}

theorem normalize_smooth (hc : ∀ᶠ y in 𝓝 x, ContinuousAt Q y)
    (hi : ∀ᶠ y in 𝓝 x, Q y*Q y = Q y)
    (hd : ∀ᶠ y in 𝓝 x, ∃ A, Jet (off Q) y A) :
    ∃ F : W → (W →L[ℝ] W), ContDiffAt ℝ 1 F x ∧ ∀ᶠ y in 𝓝 x, Graph (Q x) (Q y) (F y) := by
  let K (y : W) := graphChange (Q x) (Q y)
  let F (y : W) := normalize (Q x) (Q y)
  have hC := hi.self_of_nhds
  have hK : K x = 1 := by
    change Q x * Q x + (1-Q x)*(1-Q x) = 1
    rw [hC,mul_sub,mul_one,sub_mul,one_mul,hC,sub_self,sub_zero,add_sub_cancel]
  have hck (y) (h : ContinuousAt Q y) : ContinuousAt K y :=
    (continuousAt_const.mul h).add (continuousAt_const.mul (continuousAt_const.sub h))
  have ho : (K x).IsInvertible := by
    rw [hK]
    exact ⟨ContinuousLinearEquiv.refl ℝ W,rfl⟩
  have ht := (hck _ hc.self_of_nhds).eventually ho.eventually_nhds
  have hg : ∀ᶠ y in 𝓝 x, Graph (Q x) (Q y) (F y) := by
    filter_upwards [hi,ht] with y hy ht
    exact graph_identity hC hy ht
  refine ⟨F,contDiffAt_of_jet ?_,hg⟩
  filter_upwards [hc,ht,hd,eventually_eventually_nhds.mpr hg] with y hy hk hj hG
  have hf : ContinuousAt F y :=
    ((hk.contDiffAt_map_inverse (n := 1)).continuousAt.comp (hck _ hy)).mul continuousAt_const
  have hOp : ContinuousAt (fun p : W × W => sandwich (1-F p.2) (F p.1)) (y,y) :=
    continuous_sandwich ((continuousAt_const.sub hf).comp (f := Prod.snd) (x := (y,y)) continuousAt_snd)
      (hf.comp (f := Prod.fst) (x := (y,y)) continuousAt_fst)
  obtain ⟨A,hA⟩ := hj
  refine ⟨(sandwich (1-F y) (F y)).comp A,fun ε hε => ?_⟩
  filter_upwards [hA.apply hOp _ hε,prod_mem_nhds hG hG] with p hp hh
  rw [delta,hh.1.difference hh.2]
  exact hp

end OneSided.UnstableRegular
