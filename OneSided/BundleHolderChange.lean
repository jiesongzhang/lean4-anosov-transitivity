module

public import OneSided.BundleHolderFrames
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tangent transport in fixed local trivializations

For a pair of nearby points, transport via the chosen chart is bounded.
Composition with the derivative of a smooth map differs from transport
in the next chart by a Lipschitz error in the base distance.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Set
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

def domain (a : M) : Set M := (trivializationAt W (TangentSpace I) a).baseSet

def read (a x : M) : TangentSpace I x →L[ℝ] W :=
  (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ x

def write (a x : M) : W →L[ℝ] TangentSpace I x :=
  (trivializationAt W (TangentSpace I) a).symmL ℝ x

def carry (a x y : M) : TangentSpace I x →L[ℝ] TangentSpace I y :=
  (write I a y).comp (read I a x)

def transition (a b x : M) : W →L[ℝ] W :=
  (read I b x).comp (write I a x)

def derivative (f : M → M) (a b x : M) : W →L[ℝ] W :=
  (read I b (f x)).comp ((mfderiv I I f x).comp (write I a x))

theorem mem_domain (x : M) : x ∈ domain I x := FiberBundle.mem_baseSet_trivializationAt' _

theorem domain_nhds (x : M) : domain I x ∈ 𝓝 x :=
  (trivializationAt W (TangentSpace I) x).open_baseSet.mem_nhds (mem_domain I x)

variable {I} {a b x : M}

theorem domain_near (h : x ∈ domain I a) : domain I a ∈ 𝓝 x :=
  (trivializationAt W (TangentSpace I) a).open_baseSet.mem_nhds h

theorem write_read (h : x ∈ domain I a) (v : TangentSpace I x) :
    write I a x (read I a x v) = v :=
  (trivializationAt W (TangentSpace I) a).symmL_continuousLinearMapAt h v

theorem read_write (h : x ∈ domain I a) (v : W) :
    read I a x (write I a x v) = v :=
  (trivializationAt W (TangentSpace I) a).continuousLinearMapAt_symmL h v


set_option backward.isDefEq.respectTransparency false in
theorem transition_smooth [IsManifold I 2 M]
    (ha : x ∈ domain I a) (hb : x ∈ domain I b) :
    ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W) 1 (transition I a b) x := by
  let A := trivializationAt W (TangentSpace I) a
  let B := trivializationAt W (TangentSpace I) b
  have h := contMDiffAt_coordChangeL (e := A) (e' := B) (IB := I) (n := 1) ha hb
  apply h.congr_of_eventuallyEq
  filter_upwards [domain_near ha,domain_near hb] with y hy hz
  ext w
  change B.continuousLinearMapAt ℝ y (A.symmL ℝ y w) = A.coordChangeL ℝ B y w
  rw [B.continuousLinearMapAt_apply_of_mem ℝ hz,A.symmL_apply hy,
    A.coordChangeL_apply (R := ℝ) B ⟨hy,hz⟩]

set_option backward.isDefEq.respectTransparency false in
theorem derivative_smooth [IsManifold I 2 M] {f : M → M}
    (hf : ContMDiffAt I I 2 f x) (ha : x ∈ domain I a) (hb : f x ∈ domain I b) :
    ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W) 1 (derivative I f a b) x := by
  have hd : ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W) 1 (derivative I f x (f x)) x :=
    hf.mfderiv_const (by norm_num)
  have hc := (transition_smooth (mem_domain I (f x)) hb).comp x (hf.of_le one_le_two)
  have hs := transition_smooth ha (mem_domain I x)
  apply (hc.clm_comp (hd.clm_comp hs)).congr_of_eventuallyEq
  filter_upwards [domain_nhds I x,hf.continuousAt.eventually (domain_nhds I (f x))]
    with y hy hz
  ext w
  change read I b (f y) (mfderiv I I f y (write I a y w)) =
    read I b (f y) (write I (f x) (f y) (read I (f x) (f y)
      (mfderiv I I f y (write I x y (read I x y (write I a y w))))))
  rw [write_read hy,write_read hz]

end OneSided.BundleHolder
