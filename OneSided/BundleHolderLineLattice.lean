module

public import OneSided.BundleHolderLineSplitting
public import OneSided.SpectrumBridgeTorusGroup

/-!
# Nonzero integral points do not have bounded backward orbits

Such an orbit would be a bounded sequence in the lattice. Two terms
therefore agree, by local injectivity of reduction modulo one. The
resulting periodicity contradicts linear expansivity.
-/

@[expose] public section
open Function Filter Topology Metric
namespace OneSided.TorusLine

variable {n : ℕ}

theorem integer_sub {x y : RealCoords n} (hx : IntegerPoint x) (hy : IntegerPoint y) :
    IntegerPoint (x - y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a-b,by rw [Int.cast_sub,ha,hb]; rfl⟩

theorem integer_add {x y : RealCoords n} (hx : IntegerPoint x) (hy : IntegerPoint y) :
    IntegerPoint (x + y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by rw [Int.cast_add,ha,hb]; rfl⟩

theorem repeat_integer (u : ℕ → RealCoords n) (hu : ∀ i, IntegerPoint (u i))
    {C : ℝ} (hb : ∀ i, ‖u i‖ ≤ C) : ∃ i j, i < j ∧ u i = u j := by
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : RealCoords n) C).tendsto_subseq
    (x := u) (fun i => mem_closedBall_zero_iff.mpr (hb i))
  obtain ⟨e,he,h⟩ := SpectrumBridge.modOne_local v
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (hv.eventually (e.open_source.eventually_mem he))
  refine ⟨φ k,φ (k+1),hφ (Nat.lt_succ_self _),e.injOn (hk k le_rfl)
    (hk (k+1) (Nat.le_succ _)) ?_⟩
  rw [← h,modOne_eq]
  exact integer_sub (hu _) (hu _)

variable {A : RealCoords n ≃L[ℝ] RealCoords n}

theorem integer_backward_zero (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    (hi : ∀ x, IntegerPoint (A x) ↔ IntegerPoint x) {x : RealCoords n} (hx : IntegerPoint x)
    (hb : x ∈ bounded A.symm) : x = 0 := by
  refine two_sided_zero hA ?_ hb
  obtain ⟨C,hC⟩ := hb
  have hu (i : ℕ) : IntegerPoint (A.symm^[i] x) := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [iterate_succ_apply',← hi,A.apply_symm_apply]; exact ih
  obtain ⟨i,j,hij,he⟩ := repeat_integer (fun i => A.symm^[i] x) hu
    (C := C) (fun i => by rw [← pow_apply]; exact hC i)
  let p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hij
  have he' : A.symm^[p] x = x := by
    apply A.symm.injective.iterate i
    rw [← iterate_add_apply,show i+p=j by unfold p; omega]
    exact he.symm
  have hf : A^[p] x = x := by
    have H : LeftInverse (⇑A) (⇑A.symm) := A.apply_symm_apply
    simpa only [he'] using H.iterate p x
  refine mem_of_multiple hp ⟨‖x‖,fun k => ?_⟩
  rw [pow_apply,iterate_mul]
  exact le_of_eq (congrArg norm ((show IsFixedPt (⇑A)^[p] x from hf).iterate k))

end OneSided.TorusLine
