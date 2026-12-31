module

public import OneSided.VectorModelMalcev
public import OneSided.VectorModelAverage

/-!
# Correcting the defect of an affine action one central layer at a time

For offsets a, use the prospective action x ↦ α(g)(x) a(g). The right
defect of composition depends only on the two finite cosets. Associativity
gives a cocycle identity. Averaging it in the last variable decreases the
central height of every defect by one.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevLattice
open Function LogCoordinates LogCoordinates.GroupChart

variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {N : Subgroup Γ} [N.Normal] (D : MalcevLattice N G)

def defect (a : Γ → G) (g h : Γ) : G := (a (g*h))⁻¹ * D.α g (a h) * a g

def Exact (a : Γ → G) : Prop := ∀ g h, D.α g (a h) * a g = a (g*h)

variable [IsTopologicalGroup G] {a : Γ → G} (ha : D.Offsets a)
include ha in
theorem defect_left (n : N) (g h : Γ) :
    D.defect a (n.val*g) h = D.defect a g h := by
  rw [defect, defect, mul_assoc n.val, ha, ha, D.α_mul, D.α_sub]
  group

include ha in
omit [IsTopologicalGroup G] in
theorem defect_right (g : Γ) (n : N) (h : Γ) :
    D.defect a g (n.val*h) = D.defect a g h := by
  have he : g * (n.val*h) = (MulAut.conjNormal g n).val * (g*h) := by
    rw [MulAut.conjNormal_apply]; group
  rw [defect, defect, he, ha, ha, map_mul, D.α_i]
  group

theorem defect_identity (a : Γ → G) (g h k : Γ) :
    D.defect a (g*h) k * D.defect a g h =
      D.defect a g (h*k) * D.linear a g (D.defect a h k) := by
  simp only [defect, D.linear_apply, map_mul, map_inv, D.α_mul, mul_assoc]
  group

theorem correction (a b : Γ → G) (g h : Γ) :
    D.defect (fun k => a k * (b k)⁻¹) g h =
      b (g*h) * D.defect a g h * (D.linear a g (b h))⁻¹ * (b g)⁻¹ := by
  simp only [defect, D.linear_apply, map_mul, map_inv]
  group

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (P : GroupChart W G) [N.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

def average (P : GroupChart W G) (N : Subgroup Γ) [N.Normal] [N.FiniteIndex]
    (f : Γ → G) : G := P.mean (fun q : Γ ⧸ N => f (rep N q))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ W] in
theorem average_shift (f : Γ → G) (hf : ∀ (n : N) h, f (n.val*h) = f h) (h : Γ) :
    average P N (fun k => f (h*k)) = average P N f := by
  let e := Equiv.mulLeft (QuotientGroup.mk' N h)
  have he (q : Γ ⧸ N) : f (h * rep N q) = f (rep N (e q)) := by
    obtain ⟨n,hn⟩ := cosets (show QuotientGroup.mk' N (h * rep N q) =
        QuotientGroup.mk' N (rep N (e q)) by rw [map_mul, rep_eq, rep_eq]; rfl)
    rw [hn, hf]
  exact (congrArg P.mean (funext he)).trans (P.mean_perm (fun q => f (rep N q)) e)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ W] in
theorem average_const (g : G) : average P N (fun _ => g) = g :=
  P.mean_const _

omit [IsTopologicalGroup G] in
theorem average_map (F : G ≃ₜ* G) (f : Γ → G) :
    average P N (fun k => F (f k)) = F (average P N f) := P.mean_map F _

omit [IsTopologicalGroup G] in
theorem average_mul {n : ℕ} (f g : Γ → G) (hf : ∀ i, f i ∈ centerStep G (n+1))
    (hg : ∀ i, g i ∈ centerStep G (n+1)) :
    cp G n (average P N (fun i => f i * g i)) =
      cp G n (average P N f) * cp G n (average P N g) :=
  P.mean_mul (fun q => hf (rep N q)) (fun q => hg (rep N q))

omit [IsTopologicalGroup G] in
theorem map_central (F : G ≃ₜ* G) {n : ℕ} {x : G} (h : x ∈ centerStep G n) :
    F x ∈ centerStep G n := by
  change x ∈ (Subgroup.upperCentralSeries G n).comap F.toMulEquiv
  rwa [Subgroup.comap_upperCentralSeries]

include ha in
include P in
theorem lower_defect (n : ℕ) (h : ∀ g k, D.defect a g k ∈ centerStep G (n+1)) :
    ∃ a', D.Offsets a' ∧ ∀ g k, D.defect a' g k ∈ centerStep G n := by
  let b (g : Γ) := average P N (D.defect a g)
  refine ⟨fun g => a g * (b g)⁻¹, ?_, ?_⟩
  · intro m g
    have he : b (m.val*g) = b g :=
      congrArg (average P N) (funext (D.defect_left ha m g))
    change a (m.val*g) * (b (m.val*g))⁻¹ = D.i m * (a g * (b g)⁻¹)
    rw [he, ha, mul_assoc]
  intro g k
  have he := congrArg (fun f => cp G n (average P N f)) (funext (D.defect_identity a g k))
  change cp G n (average P N (fun t => D.defect a (g*k) t * D.defect a g k)) =
    cp G n (average P N (fun t => D.defect a g (k*t) * D.linear a g (D.defect a k t))) at he
  rw [average_mul P (D.defect a (g*k)) (fun _ => D.defect a g k) (h _) (fun _ => h _ _),
    average_const, average_mul P (fun t => D.defect a g (k*t))
      (fun t => D.linear a g (D.defect a k t)) (fun _ => h _ _)
      (fun t => map_central _ (h k t)), average_map,
    average_shift P (D.defect a g) (D.defect_right ha g)] at he
  change cp G n (b (g*k)) * cp G n (D.defect a g k) =
    cp G n (b g) * cp G n (D.linear a g (b k)) at he
  apply (QuotientGroup.eq_one_iff _).mp
  rw [D.correction]
  change cp G n _ = 1
  rw [map_mul, map_mul, map_mul, he, map_inv, map_inv, mul_inv_cancel_right, mul_inv_cancel]

include P in
theorem exact_offsets [Group.IsNilpotent G] : ∃ a, D.Offsets a ∧ D.Exact a := by
  have descend (n : ℕ) (a : Γ → G) (ha : D.Offsets a)
      (h : ∀ g k, D.defect a g k ∈ centerStep G n) : ∃ a, D.Offsets a ∧ D.Exact a := by
    induction n generalizing a with
    | zero =>
      refine ⟨a, ha, fun g k => ?_⟩
      have he : D.defect a g k = 1 := Subgroup.mem_bot.mp (h g k)
      rw [defect, mul_assoc, inv_mul_eq_one] at he
      exact he.symm
    | succ n ih =>
      obtain ⟨a', ha', he⟩ := D.lower_defect ha P n h
      exact ih a' ha' he
  obtain ⟨k, hk⟩ := Group.IsNilpotent.nilpotent G
  obtain ⟨a, ha⟩ := D.exists_offsets
  exact descend k a ha (by simp [centerStep, hk])

end OneSided.MalcevLattice
