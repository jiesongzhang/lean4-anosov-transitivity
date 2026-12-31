module

public import OneSided.ProductCoverShadow

/-!
# Fixed points of arbitrary lifts of positive powers

Two lifts have identical distance distortion for every integer time.
Changing lifts at each time therefore transports the shadowing of a
constant pseudo-orbit. Expansiveness makes the resulting bounded orbit
a single fixed point.
-/

@[expose] public section

open Function Filter Set Metric Topology Dynamics
namespace OneSided.ProductCover.Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ}
  {f : M ≃ₜ M} {F W : Total h hs x ≃ₜ Total h hs x}

theorem lift_distortion (hf : Semiconj proj F f) (hw : Semiconj proj W f)
    (n : ℤ) (e w) : dist ((F^n) e) ((F^n) w) = dist ((W^n) e) ((W^n) w) := by
  let D := (W^n).symm.trans (F^n)
  have hd (v) : (D v).proj = v.proj := by
    obtain ⟨u,rfl⟩ := (W^n).surjective v
    simp only [D,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
      matched_iterates hf,matched_iterates hw]
  simpa only [D,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
    (preserves_isometry D hd).dist_eq ((W^n) e) ((W^n) w)

theorem fixed_other_lift (hf : Semiconj proj F f) (hw : Semiconj proj W f)
    (ex : BoundedExpansive F) (sh : GlobalShadow F) : ∃! z, W z = z := by
  let o : Total h hs x := mk (OrbitLeaf.center A x,OrbitLeaf.center U x)
  let u (n : ℤ) := (F^n) ((W^n).symm o)
  have hu (z) (n : ℤ) : dist ((F^n) z) (u n) = dist ((W^n) z) o := by
    rw [show u n = _ from rfl,lift_distortion hf hw,(W^n).apply_symm_apply]
  have he : BoundedExpansive W := by
    rintro z y ⟨C,hC⟩
    exact ex z y ⟨C,fun n => (lift_distortion hf hw n z y).trans_le (hC n)⟩
  obtain ⟨C,hC⟩ := sh (dist (W o) o)
  have ha (n) : dist (F (u n)) (u (n+1)) ≤ dist (W o) o := by
    have hn := hu ((W^n).symm o) (n+1)
    rw [add_comm n,homeomorph_zpow_add_apply,homeomorph_zpow_add_apply,zpow_one,zpow_one,
      Homeomorph.apply_symm_apply,add_comm (1 : ℤ)] at hn
    exact hn.le
  obtain ⟨z,hz⟩ := hC u ha
  have hb (n : ℤ) : dist ((W^n) z) o ≤ C := (hu z n).symm.trans_le (hz n)
  have hz' : W z = z := by
    refine he _ _ ⟨C+C,fun n => (dist_triangle_right _ _ o).trans (add_le_add ?_ (hb n))⟩
    simpa only [homeomorph_zpow_add_apply,zpow_one] using hb (n+1)
  refine ⟨z,hz',fun w hw' => ?_⟩
  have ht (v) (hv : W v = v) (n : ℤ) : (W^n) v = v := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [homeomorph_zpow_add_apply,zpow_one,hv,ih]
    | pred n ih =>
      apply W.injective
      have eq := (zpow_add W 1 (-↑n - 1)).symm
      rw [zpow_one,show 1 + (-↑n - 1 : ℤ) = -↑n by omega] at eq
      rw [← Homeomorph.mul_apply,eq,ih,hv]
  exact he w z ⟨dist w z,fun n => by rw [ht w hw',ht z hz']⟩


theorem fixed_power [PreconnectedSpace M] (hr : 0 < r) (Q : Quantitative A U r)
    {N : ℕ} (hN : 0 < N) (hg : power f N = g) (hf : Semiconj proj F f)
    {k : ℕ} (hk : 0 < k) (hw : Semiconj proj W (power f k)) : ∃! z, W z = z := by
  have hl : Semiconj proj (power F k) (power f k) := hf.iterate_right k
  exact fixed_other_lift hl hw (expansive_power (lift_linear hr Q hf) hk
    (bounded_product hr Q hN hg hf).expansive) (shadow_power hk (global_shadow hr Q hN hg hf))

end OneSided.ProductCover.Total
