module

public import OneSided.CompactSelection
public import OneSided.BlockRemainder

/-!
# Centered charts indexed by a compact space of frames

A point can admit many charts. Use a continuous projection from the
index space onto the manifold, without a choice of continuous section.
In this family only exact steps need to have a hyperbolic splitting.
-/

@[expose] public section
open Function Filter Topology Metric Set
open scoped NNReal
namespace OneSided

structure FrameAtlas (M T E V : Type) [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  π : T → M
  proj : Continuous π
  onto : Surjective π
  φ : T → E × V → M
  χ : T → M → E × V
  center : ∀ t, φ t 0 = π t
  d : ℝ
  radius : 0 < d
  A : ℝ
  B : ℝ
  posA : 0 < A
  posB : 0 < B
  left : ∀ t z, ‖z‖ < d → χ t (φ t z) = z
  right : ∀ t x, dist (π t) x < d → φ t (χ t x) = x
  chart : ∀ t z w, ‖z‖ < d → ‖w‖ < d → dist (φ t z) (φ t w) ≤ A * dist z w
  lift : ∀ t x, dist (π t) x < d → ‖χ t x‖ ≤ B * dist (π t) x

namespace FrameAtlas
variable {M T E V : Type} [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (F : FrameAtlas M T E V)

def step (f : M ≃ₜ M) (p q : T) : E × V → E × V := F.χ q ∘ f ∘ F.φ p

noncomputable def D (f : M ≃ₜ M) (p q : T) (z : E × V) :=
  fderiv ℝ (F.step f p q) z

def exactPairs (f : M ≃ₜ M) : Set (T × T) := {u | f (F.π u.1) = F.π u.2}

theorem zero {p q : T} (h : f (F.π p) = F.π q) : F.step f p q 0 = 0 := by
  have hl := F.left q 0 (norm_zero.trans_lt F.radius)
  simp only [F.center] at hl
  simp only [step,comp_apply,F.center,h,hl]

theorem at_zero (p : T) :
    Tendsto (fun y : T × E × V => F.φ y.1 y.2) (𝓝 (p,0)) (𝓝 (F.π p)) := by
  have hp : Tendsto (fun y : T × E × V => F.π y.1) (𝓝 (p,0)) (𝓝 (F.π p)) :=
    (F.proj.comp continuous_fst).tendsto _
  apply hp.congr_dist
  have hz : Tendsto (fun y : T × E × V => ‖y.2‖) (𝓝 (p,0)) (𝓝 0) := by
    simpa using (continuous_snd.norm.tendsto (p,(0 : E × V)))
  have h0 := hz.const_mul F.A
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hz.eventually_lt_const F.radius] with y hy
  have h := F.chart y.1 0 y.2 (norm_zero.trans_lt F.radius) hy
  rwa [F.center,dist_zero_left] at h

theorem near {p q : T} (h : f (F.π p) = F.π q) :
    ∀ᶠ w : (T × T) × E × V in 𝓝 ((p,q),0),
      dist (F.π w.1.2) (f (F.φ w.1.1 w.2)) < F.d := by
  have hp : Tendsto (fun w : (T × T) × E × V => (w.1.1,w.2))
      (𝓝 ((p,q),0)) (𝓝 (p,0)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hq : Tendsto (fun w : (T × T) × E × V => F.π w.1.2)
      (𝓝 ((p,q),0)) (𝓝 (F.π q)) := (F.proj.comp continuous_fst.snd).tendsto _
  have he := hq.dist ((f.continuous.tendsto _).comp ((F.at_zero p).comp hp))
  rw [h,dist_self] at he
  exact he.eventually_lt_const F.radius

theorem step_germ {p q : T} (h : f (F.π p) = F.π q) :
    f ∘ F.φ p =ᶠ[𝓝 0] F.φ q ∘ F.step f p q := by
  have ht : Tendsto (fun z : E × V => ((p,q),z)) (𝓝 0) (𝓝 ((p,q),0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually (F.near h)).mono (fun _ hz => (F.right q _ hz).symm)

/-- Only a derivative continuity assertion at the exact steps. -/
def Joint (f : M ≃ₜ M) : Prop :=
  ∀ p q, f (F.π p) = F.π q →
    ContinuousAt (fun w : (T × T) × E × V => F.D f w.1.1 w.1.2 w.2) ((p,q),0)

/-- All comparisons of derivatives are made on exact steps. -/
structure Diagonal (f : M ≃ₜ M) (a : ℝ≥0) : Prop where
  lt : a < 1
  block : ∀ p q, f (F.π p) = F.π q → ∃ (P : E ≃L[ℝ] E) (Q : V ≃L[ℝ] V),
    F.D f p q 0 = P.toContinuousLinearMap.prodMap Q.toContinuousLinearMap ∧
    ‖P.toContinuousLinearMap‖ ≤ (a : ℝ) ∧ ‖Q.symm.toContinuousLinearMap‖ ≤ (a : ℝ)

end FrameAtlas
end OneSided
