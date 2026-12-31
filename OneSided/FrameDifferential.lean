module

public import OneSided.FrameSelection
public import OneSided.LocalCoordinates
public import OneSided.StableRestriction
public import OneSided.InvariantBlocks

/-!
# Expressing an invariant splitting in arbitrary adapted frames

The horizontal and vertical coordinate axes are normalized separately.
We do not assume orthogonality of the two subspaces. We derive the
matrix on an exact step by differentiating the identity between the
actual maps. Only one time step is involved.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology Metric Set
open scoped NNReal

namespace OneSided.FrameAtlas
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {F : FrameAtlas M T E V}

def Smooth (F : FrameAtlas M T E V) (I : ModelWithCorners ℝ W H) : Prop :=
  ∀ p z, ‖z‖ < F.d → IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (F.φ p) z

namespace Smooth

variable (h : F.Smooth I)
include h

theorem center (p : T) : IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (F.φ p) 0 :=
  h p 0 (norm_zero.trans_lt F.radius)

theorem inverse (p : T) (x : M) (hx : dist (F.π p) x < F.d)
    (hz : ‖F.χ p x‖ < F.d) : ContMDiffAt I 𝓘(ℝ,E × V) 1 (F.χ p) x := by
  have L := h p _ hz
  have hi := L.contMDiffAt_localInverse
  have he := L.localInverse_left_inv L.localInverse_mem_target
  have hr := L.localInverse_eventuallyEq_right
  rw [F.right p x hx] at hi he hr
  have hm : L.localInverse x ∈ ball 0 F.d := by rw [he,mem_ball,dist_zero_right]; exact hz
  apply hi.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually (isOpen_ball.mem_nhds hm),hr] with y hy hr'
  change F.φ p (L.localInverse y) = y at hr'
  rw [dist_zero_right] at hy
  exact (congrArg (F.χ p) hr'.symm).trans (F.left p _ hy)

theorem steps (hf : ContMDiff I I 1 f) : F.NearDifferentiable f := by
  rintro ⟨p,q⟩ (he : f (F.π p) = F.π q)
  have hp : Tendsto (fun w : (T × T) × E × V => (w.1.1,w.2))
      (𝓝 ((p,q),0)) (𝓝 (p,0)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hq : Tendsto (fun w : (T × T) × E × V => F.π w.1.2)
      (𝓝 ((p,q),0)) (𝓝 (F.π q)) := (F.proj.comp continuous_fst.snd).tendsto _
  have hd := hq.dist ((f.continuous.tendsto _).comp ((F.at_zero p).comp hp))
  rw [he,dist_self] at hd
  filter_upwards [F.near he,hd.eventually_lt_const (div_pos F.radius F.posB),
    continuousAt_snd.eventually (ball_mem_nhds _ F.radius)] with y hy hsmall hz
  rw [dist_zero_right] at hz
  have hl := (F.lift _ _ hy).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ F.posB).mp hsmall))
  have hx := (h.inverse _ _ hy hl).comp y.2
    ((hf _).comp y.2 (h _ _ hz).contMDiffAt)
  exact (contMDiffAt_iff_contDiffAt.mp hx).differentiableAt one_ne_zero

end Smooth

noncomputable def frame (F : FrameAtlas M T E V) (I : ModelWithCorners ℝ W H)
    (p : T) (v : E × V) : TangentSpace I (F.π p) :=
  tangentSpaceCast I (F.φ p 0) (F.π p) (mfderiv 𝓘(ℝ, E × V) I (F.φ p) 0 v)

theorem Smooth.injective (h : F.Smooth I) (p : T) : Injective (F.frame I p) := by
  intro u v huv
  exact ((h.center p).mfderivToContinuousLinearEquiv one_ne_zero).injective huv

theorem Smooth.derivative (h : F.Smooth I) (hf : ContMDiff I I 1 f)
    {p q : T} (he : f (F.π p) = F.π q) (v : E × V) :
    tangentSpaceCast I (f (F.π p)) (F.π q) (mfderiv I I f (F.π p) (F.frame I p v)) =
      F.frame I q (F.D f p q 0 v) := by
  have ht := ((h.steps hf) (p,q) he).self_of_nhds.hasFDerivAt
  have hT : HasMFDerivAt 𝓘(ℝ,E × V) 𝓘(ℝ,E × V) (F.step f p q) 0 (F.D f p q 0) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ht
  have h₁ := mfderiv_comp_apply_of_eq (0 : E × V)
    ((hf _).mdifferentiableAt one_ne_zero) ((h.center p).mdifferentiableAt one_ne_zero)
    (F.center p) v
  have h₂ := mfderiv_comp_apply_of_eq (0 : E × V)
    ((h.center q).mdifferentiableAt one_ne_zero) hT.mdifferentiableAt (F.zero he) v
  rw [hT.mfderiv] at h₂
  rw [(F.step_germ he).mfderiv_eq (I := 𝓘(ℝ, E × V)) (I' := I)] at h₁
  exact h₁.symm.trans h₂

end OneSided.FrameAtlas
