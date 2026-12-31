module

public import OneSided.HorizontalProbes
public import OneSided.BlockSettings

/-!
# The stable step is Hölder in the moving frames

At base separation s use a horizontal probe of length t = s^(α/(1+α)).
Then the two errors s^α and t^(1+α) have the same size. Dividing by t
gives the exponent α²/(1+α). We use this bound only for the stable row.
-/

@[expose] public section
open Filter Function Metric Set Topology

namespace OneSided.BlockCharts.HolderChords

private theorem balance {s β α K R L : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h : β + β*α = α) :
    let t := s^β
    K * s^α + K * (R*t)^α * (R*t) + K * (L*s)^α + K * (R*t)^α * (R*t) =
      t * ((K * (1 + 2*R^α*R + L^α)) * s^(β*α)) := by
  dsimp only
  rw [Real.mul_rpow hR (by positivity),Real.mul_rpow hL hs.le,← Real.rpow_mul hs.le]
  have he : s^α = s^β * s^(β*α) := by rw [← Real.rpow_add hs,h]
  rw [he]
  ring

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M ≃ₜ M} {B : BlockCharts f E V} {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)

include G

theorem stable_holder :
    ∃ α K ρ : ℝ, 0 < α ∧ 0 ≤ K ∧ 0 < ρ ∧ ∀ x y, dist x y < ρ →
      ‖difference B J x y‖ ≤ K * dist x y ^ α := by
  obtain ⟨d,L,R,hd,hL,hR,h⟩ := G.probes
  have ha := G.positive
  have hK := G.nonneg
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let β := G.α / (1+G.α)
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb'' : β + β*G.α = G.α := by unfold β; field_simp
  let K := G.K * (1 + 2*R^G.α*R + L^G.α)
  have hp : 0 ≤ K := by unfold K; positivity
  have ht : Tendsto (fun s : ℝ => s^β) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero hb
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_lt_const hd)
  refine ⟨β*G.α,K,min ρ 1,mul_pos hb ha,hp,lt_min hρ zero_lt_one,fun x y hxy => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hp (Real.rpow_nonneg dist_nonneg _))
  intro u hu
  rcases eq_or_ne x y with rfl | hne
  · simp [difference,Real.zero_rpow (mul_pos hb ha).ne']
  have hs := dist_pos.mpr hne
  let t := dist x y ^ β
  have ht₀ : 0 < t := by unfold t; positivity
  have hle : dist x y ≤ t :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hs
      (hxy.le.trans (min_le_right _ _)) hb')
  have ht' : t < d := hρ' (y := dist x y)
    (by rw [dist_zero_right,Real.norm_of_nonneg hs.le]; exact hxy.trans_le (min_le_left _ _))
  have he := h x y t ht₀ ht' hle (t • u)
    (by rw [norm_smul,hu,mul_one,Real.norm_of_nonneg ht₀.le])
  rw [map_smul,norm_smul,Real.norm_of_nonneg ht₀.le] at he
  apply le_of_mul_le_mul_left _ ht₀
  exact he.trans_eq (balance hs hR'.le hL.le hb'')

variable [FiniteDimensional ℝ E]

/-- There are no independent Lipschitz or step matrix inputs. -/
noncomputable def settings (G : B.HolderChords J) (metric : B.HorizontalMetric) : B.Settings :=
  let α := G.stable_holder.choose
  let L := G.stable_holder.choose_spec.choose
  let ρ := G.stable_holder.choose_spec.choose_spec.choose
  let h := G.stable_holder.choose_spec.choose_spec.choose_spec
  ⟨B.ambient_forward,B.ambient_inverse J
    (Settings.regular_of_bound J h.1 h.2.2.1 h.2.2.2),metric,J,α,L,ρ,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end OneSided.BlockCharts.HolderChords
