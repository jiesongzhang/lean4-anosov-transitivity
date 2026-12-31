module

public import OneSided.HolonomyChords
public import OneSided.HolonomyFrames

/-!
# Comparing the two chords at the stopping time

Both unstable legs have exponentially small ambient length at this
time. Hölder dependence of stable chords on their endpoints suffices,
even after multiplying the error by the entire distortion of the source
product. This is where the choice of the shrinking radius is used.
-/

@[expose] public section
open Function Filter Set Topology

namespace OneSided

theorem Subexp.small_ratio {D : ℕ → ℝ} (h : Subexp D)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (L : ℝ) (hL : 0 ≤ L) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, D n * (a^n * L) ≤ b^n * d := by
  have hb := ha.trans_lt hab
  obtain ⟨R,q,_,hq,hq',hu⟩ := h.geometric_decay
    (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul R).mul_const L
  rw [mul_zero,zero_mul] at ht
  filter_upwards [ht.eventually_lt_const hd] with i hi
  have hs := (mul_le_mul_of_nonneg_right (hu i) hL).trans hi.le
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hb _),mul_comm d,
    mul_assoc] at hs
  exact hs

private theorem legs_small {θ b s : ℝ} (ht : 0 ≤ θ) (hb : θ < b) (hs : 0 < s)
    (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, θ^n * r ≤ b^n * s := by
  have hp := ht.trans_lt hb
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ht hp.le) ((div_lt_one hp).mpr hb)).mul_const r
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_lt_const hs] with i hi
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hp _),mul_comm s] at hi
  exact hi.le

namespace Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E} {H : C.StepCharts}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} {δ b ε R : ℝ}

/-- If the larger chord is at the stopping scale, the source chord
alone already has at least half that size. -/
private theorem stop_source {x y z w : M} {d r : ℝ} (hx : dist x y ≤ d)
    (hz : dist z w ≤ d) (hd : d * 4 ≤ r) (hs : r ≤ max (dist x z) (dist y w)) :
    r ≤ 2 * dist x z := by
  have h := dist_triangle y x w
  rw [dist_comm y x] at h
  rcases le_max_iff.mp hs with h₁ | h₁
  · linarith only [h₁,dist_nonneg (x := x) (y := z)]
  · linarith only [h₁,hx,hz,hd,h,dist_triangle x z w]

namespace Chords

variable [CompactSpace M] [Nontrivial E] (V : H.Chords A)

theorem stopping_error (h11 : C.Equation11)
    (hb : U.θ < b) (hb' : U.θ ^ V.α < b) (hδ : 0 < δ) (he : 0 < ε) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ x y z w : M,
      z ∈ orbitCore (power f N) V.ρ x → w ∈ orbitCore (power f N) V.ρ y →
      dist x y ≤ U.θ^n * δ → dist z w ≤ U.θ^n * δ →
      b^n * R ≤ max (dist x z) (dist y w) →
      distortion (C.block N n x) * dist (V.v y w) (H.identify x y (V.v x z)) ≤
        ε * ‖V.v x z‖ := by
  cases isEmpty_or_nonempty M with
  | inl h => exact Eventually.of_forall fun _ x => isEmptyElim x
  | inr h =>
    have hK := zero_lt_one.trans_le V.bound
    have hh := ((C.subexp_of_eq11 h11).iterate N).small_ratio
      (Real.rpow_nonneg U.nonneg V.α) hb' (V.K*(δ+δ)^V.α * (2*V.K))
      (by positivity) (mul_pos hR he)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const δ
    rw [zero_mul] at ht
    filter_upwards [hh,legs_small U.nonneg hb hR (δ*4),ht.eventually_lt_const V.pos]
      with n hn hs hr
    intro x y z w hz hw hxz hyw hsize
    rw [← mul_assoc] at hs
    have hl := (stop_source hxz hyw hs hsize).trans
      (mul_le_mul_of_nonneg_left (V.lower x z hz) zero_le_two)
    have hcomp := V.compare _ _ _ _ hz hw (hxz.trans_lt hr) (hyw.trans_lt hr)
    have hd := Real.rpow_le_rpow (add_nonneg dist_nonneg dist_nonneg)
      (add_le_add hxz hyw) V.positive.le
    rw [← mul_add,Real.mul_rpow (pow_nonneg U.nonneg n) (by positivity),
      ← Real.rpow_natCast_mul U.nonneg,mul_comm (n : ℝ),Real.rpow_mul_natCast U.nonneg] at hd
    have h₁ := hcomp.trans (mul_le_mul_of_nonneg_left hd hK.le)
    have h₂ := mul_le_mul (C.dist_le_envelope x (le_refl (N*n))) h₁ dist_nonneg
      (zero_le_one.trans (C.envelope_lower _))
    apply le_of_mul_le_mul_right _ (show 0 < 2*V.K by positivity)
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2*V.K)).trans
    calc
      _ = C.envelope (N*n) * ((U.θ^V.α)^n * (V.K*(δ+δ)^V.α * (2*V.K))) := by ring
      _ ≤ _ := hn
      _ = b^n * R * ε := (mul_assoc _ _ _).symm
      _ ≤ 2 * (V.K * ‖V.v x z‖) * ε := mul_le_mul_of_nonneg_right hl he.le
      _ = _ := by ring

end Chords

omit [NormedSpace ℝ E] in
private theorem norm_add_dist (x y : E) : ‖x‖ ≤ ‖y‖ + dist x y := by
  simpa only [dist_zero_left] using dist_triangle_right (0 : E) x y

private theorem norm_dist (T : E ≃L[ℝ] E) (a b : E) :
    dist (T a) (T b) ≤ ‖T.toContinuousLinearMap‖ * dist a b := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact T.toContinuousLinearMap.le_opNorm _

private theorem distortion_control [Nontrivial E] (X : E ≃L[ℝ] E) {u v : E}
    (he : 0 ≤ ε) (hd : distortion X * dist v u ≤ ε * ‖u‖) :
    dist (X v) (X u) ≤ ε * ‖X u‖ := by
  have hl := X.symm.toContinuousLinearMap.le_opNorm (X u)
  rw [ContinuousLinearEquiv.coe_coe,X.symm_apply_apply] at hl
  apply le_of_mul_le_mul_left _ (LinearSpeed.upper_pos X.symm)
  apply (mul_le_mul_of_nonneg_left (norm_dist X v u) (LinearSpeed.upper_pos X.symm).le).trans
  rw [LinearSpeed.upper,← mul_assoc,mul_comm ‖X.symm.toContinuousLinearMap‖]
  exact (hd.trans (mul_le_mul_of_nonneg_left hl he)).trans_eq (mul_left_comm _ _ _)

theorem UniformTail.norm_le (ht : H.UniformTail N U δ) {x y : M}
    (hxy : Reach (power f N).symm U.θ δ x y) (n : ℕ) :
    ‖(H.approx N x y n).toContinuousLinearMap‖ ≤ 3 := by
  obtain ⟨q,hq,hq',h⟩ := ht
  obtain ⟨T,_,hu,hb⟩ := h x y hxy
  exact (norm_add_dist _ _).trans ((add_le_add hb
    ((hu n).trans (pow_le_one₀ hq hq'.le))).trans (by norm_num))

namespace Chords

variable [Nontrivial E] (V : H.Chords A)

theorem terminal {x z y w : M} (n : ℕ)
    (ht : H.UniformTail N U δ) (hxy : Reach (power f N).symm U.θ δ x y)
    (he : 0 ≤ ε)
    (hd : let g := power f N
          let a := g.symm^[n] x
          let c := g.symm^[n] y
          distortion (C.block N n a) * dist (V.v c (g.symm^[n] w))
            (H.identify a c (V.v a (g.symm^[n] z))) ≤ ε * ‖V.v a (g.symm^[n] z)‖) :
    dist (V.push y w n) (H.approx N x y n (V.push x z n)) ≤
      3 * (ε * ‖V.push x z n‖) := by
  let g := power f N
  let a := g.symm^[n] x
  let c := g.symm^[n] y
  let X := C.block N n a
  let I := H.identify a c
  let v := V.v c (g.symm^[n] w)
  let u := V.v a (g.symm^[n] z)
  have hd' : distortion X * dist (I.symm v) u ≤ ε * ‖u‖ := by
    rw [← I.isometry.dist_eq (I.symm v) u,I.apply_symm_apply]
    exact hd
  have eq : H.approx N x y n (X (I.symm v)) = V.push y w n := by
    unfold X a g
    rw [H.approx_apply, show H.identify _ _ (I.symm v) = v from I.apply_symm_apply v]
    rfl
  rw [← eq]
  exact (norm_dist _ _ _).trans (mul_le_mul (ht.norm_le hxy n)
    (distortion_control X he hd') dist_nonneg (by norm_num))

omit [Nontrivial E] in
private theorem combine {u v u' v' : E} {T : E ≃L[ℝ] E} (he : 0 < ε) (he' : ε ≤ 1)
    (ht : ‖T.toContinuousLinearMap‖ ≤ 3) (hu : dist u u' ≤ ‖u‖ * ε)
    (hv : dist v v' ≤ ‖v‖ * ε) (hd : dist v' (T u') ≤ 3 * (ε * ‖u'‖)) :
    dist v (T u) ≤ ε * (‖v‖ + 9 * ‖u‖) := by
  have hu' : ‖u'‖ ≤ 2 * ‖u‖ := by
    have h := norm_add_dist u' u
    rw [dist_comm] at h
    linarith only [h,hu,mul_le_of_le_one_right (norm_nonneg u) he']
  have h₁ := (norm_dist T u u').trans (mul_le_mul ht hu dist_nonneg (by norm_num))
  rw [dist_comm] at h₁
  linarith only [dist_triangle v v' (T u),dist_triangle v' (T u') (T u),hv,h₁,hd,
    mul_le_mul_of_nonneg_left hu' he.le]

variable [CompactSpace M]

/-- The two base points of each chord vary. The resulting large
normalization time may depend on both chords. The initial radius is
uniform and independent of the four endpoints. -/
theorem approximation (h11 : C.Equation11) (ht : H.UniformTail N U δ)
    (hδ : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1) (k : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x z y w,
      z ∈ orbitCore (power f N) V.ρ x → w ∈ orbitCore (power f N) V.ρ y →
      Reach (power f N).symm U.θ δ x y → Reach (power f N).symm U.θ δ z w →
      dist x z ≤ d → dist y w ≤ d → x ≠ z →
      ∃ n ≥ k, dist (V.v y w) (H.approx N x y n (V.v x z)) ≤
        ε * (‖V.v y w‖ + 9 * ‖V.v x z‖) := by
  obtain ⟨b,hb,hb'⟩ := exists_between
    (max_lt U.lt (Real.rpow_lt_one U.nonneg U.lt V.positive))
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hb
  have hp := U.nonneg.trans_lt hu
  obtain ⟨r,hr,hρ,hs⟩ := V.push_control h11 hp.le hb' he he'
  have hR := div_pos (mul_pos hp hr) (zero_lt_one.trans_le A.H_ge)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (V.stopping_error h11 hu hv hδ he hR)
  let j := max k m
  refine ⟨b^j*r/A.H^j,div_pos (mul_pos (pow_pos hp _) hr)
    (pow_pos (zero_lt_one.trans_le A.H_ge) _),?_⟩
  intro x z y w hz hw hxy hzw hx hy hne
  let g := power f N
  have hsmall (a c : M) (hd : dist a c ≤ b^j*r/A.H^j) (i : ℕ) (hi : i ≤ j) :
      dist (g.symm^[i] a) (g.symm^[i] c) ≤ b^i * r := by
    have hinv (n : ℕ) : dist (g.symm^[n] a) (g.symm^[n] c) ≤ A.H^n * dist a c := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
        exact (A.inverse _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans A.H_ge))
    exact (hinv i).trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A.H_ge hi)
      dist_nonneg).trans (((mul_comm _ _).trans_le ((le_div_iff₀
        (pow_pos (zero_lt_one.trans_le A.H_ge) _)).mp hd)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hb'.le hi) hr.le)))
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := stop_chords A hz hw V.small hp.le hb' hr hρ hne
    (k := j) (fun i hi => max_le (hsmall _ _ hx i hi) (hsmall _ _ hy i hi))
  have hd := hm n ((le_max_right _ _).trans hn) _ _ _ _ (h₁ n le_rfl).1 (h₂ n le_rfl).1
    (hxy.estimate n) (hzw.estimate n) h₃
  exact ⟨n,(le_max_left _ _).trans hn,combine he he' (ht.norm_le hxy n) (hs _ _ n h₁)
    (hs _ _ n h₂) (V.terminal n ht hxy he.le hd)⟩

end Chords
end Cocycle.StepCharts
end OneSided
