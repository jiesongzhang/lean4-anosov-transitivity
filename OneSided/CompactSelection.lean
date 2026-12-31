module

public import OneSided.UniformBlocks
import Mathlib.Tactic.Linarith

/-!
# Localization for arbitrary sections of a compact family

A section of a compact family need not be continuous. When the base
converges, a property valid in neighborhoods of every point of the
limiting fiber eventually holds for any choice of lifts. We also use
a nearest point choice on the closed set of exact steps. It is
continuous at every point of that set, which is all we need.
-/

@[expose] public section
open Set Function Filter Topology Metric
namespace OneSided

theorem eventually_of_compact_fibers {M T X : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace T] [CompactSpace T] [TopologicalSpace X]
    (π : T → M) (hp : Continuous π) (s : M → T) (hs : RightInverse s π)
    {x : X} {b : X → M} (hb : ContinuousAt b x)
    {P : X → T → Prop}
    (h : ∀ t, π t = b x → ∀ᶠ y : X × T in 𝓝 (x,t), P y.1 y.2) :
    ∀ᶠ y in 𝓝 x, P y (s (b y)) := by
  have e : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set T), π t = b y → P y t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    by_cases ht : π t = b x
    · exact (h t ht).mono (fun _ hy _ => hy)
    have hn : ∀ᶠ y : X × T in 𝓝 (x,t), π y.2 ≠ b y.1 :=
      ((hp.comp continuous_snd).continuousAt.ne_iff_eventually_ne
        (hb.comp (continuous_fst.continuousAt (x := (x,t))))).mp ht
    exact hn.mono fun _ hy he => False.elim (hy he)
  exact e.mono fun y hy => hy _ (mem_univ _) (hs _)

theorem nearest_on_compact {T : Type} [MetricSpace T] {S : Set T}
    (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ r : T → T, (∀ t, r t ∈ S) ∧ ∀ t ∈ S, r t = t ∧ ContinuousAt r t := by
  choose r hr hm using fun t : T => hc.exists_isMinOn hne
    (show Continuous (fun x : T => dist t x) from continuous_const.dist continuous_id).continuousOn
  refine ⟨r,hr,fun t ht => ?_⟩
  have he : r t = t := by
    have hl : dist t (r t) ≤ dist t t := hm t ht
    exact (dist_le_zero.mp (hl.trans (dist_self _).le)).symm
  refine ⟨he,Metric.continuousAt_iff.mpr (fun ε hε => ⟨ε/2,half_pos hε,?_⟩)⟩
  intro y hy
  rw [he]
  have hl : dist y (r y) ≤ dist y t := hm y ht
  linarith [dist_triangle (r y) y t,dist_comm y (r y)]

end OneSided
