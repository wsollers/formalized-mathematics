import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Real
noncomputable def high (n : ℕ) (x : ℝ) := sin (n*x)/√n
theorem highD (n : ℕ) (x : ℝ) : HasDerivAt (high n) (cos (n*x)*n/√n) x := by
  unfold high; simpa using! (((hasDerivAt_id' x).const_mul (n:ℝ)).sin.div_const (√n))
theorem rootInv : Tendsto (fun n : ℕ => 1/√n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem exercise_6_3_4 : TendstoUniformlyOn high (fun _ => 0) atTop univ ∧
    ∀ x l, ¬ Tendsto (fun n => deriv (high n) x) atTop (𝓝 l) := by
  constructor
  · apply byMajorant rootInv
    refine Eventually.of_forall fun n y _ => ?_
    rw [high,sub_zero,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sqrt_nonneg _)
  intro y l h
  have t : Tendsto (fun n : ℕ => cos (n*y)) atTop (𝓝 0) := by
    have u := h.mul rootInv
    rw [mul_zero] at u
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(highD n y).deriv,div_mul_div_comm,mul_self_sqrt (Nat.cast_nonneg n),mul_one,
      mul_div_cancel_right₀ _ (by positivity)]
  have p := t.comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by dsimp; omega) tendsto_id)
  have e : (0:ℝ) = 2*0^2-1 := tendsto_nhds_unique p
    ((((t.pow 2).const_mul 2).sub_const 1).congr fun n => by
      simp [Function.comp_apply,mul_assoc,cos_two_mul])
  norm_num at e
abbrev DivergentFrequencies := @exercise_6_3_4

noncomputable def bump (n : ℕ) (x : ℝ) := x/(1+n*x^2)
theorem bumpBound (n : ℕ) (hn : 0 < n) (y : ℝ) : |bump n y| ≤ 1/(2*√n) := by
  rw [bump,abs_div,abs_of_pos (show 0 < 1+(n:ℝ)*y^2 by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have u := sq_nonneg (√n*|y|-1)
  have v : (√n*|y|)^2 = (n:ℝ)*y^2 := by rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_abs]
  nlinarith

theorem exercise_6_3_3_a : TendstoUniformlyOn bump (fun _ => 0) atTop univ ∧ ∀ n : ℕ, 0 < n →
    IsMaxOn (bump n) univ (1/√n) ∧ IsMinOn (bump n) univ (-(1/√n)) := by
  constructor
  · refine byMajorant rootInv ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro y _; rw [sub_zero]
    exact (bumpBound n hn y).trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [sqrt_nonneg (n:ℝ)]))
  intro n hn
  have p : bump n (1/√n) = 1/(2*√n) := by
    rw [bump,div_pow,sq_sqrt (Nat.cast_nonneg _)]
    field_simp; ring
  have q : bump n (-(1/√n)) = -(1/(2*√n)) := by rw [← p,bump,bump,neg_sq,neg_div]
  exact ⟨fun y _ => p.symm ▸ (abs_le.mp (bumpBound n hn y)).2,
    fun y _ => q.symm ▸ (abs_le.mp (bumpBound n hn y)).1⟩
abbrev BumpExtrema := @exercise_6_3_3_a

theorem bumpD (n : ℕ) (y : ℝ) : HasDerivAt (bump n) ((1-n*y^2)/(1+n*y^2)^2) y := by
  convert! (hasDerivAt_id' y).div (((hasDerivAt_pow 2 y).const_mul (n:ℝ)).const_add 1)
    (by positivity) using 1
  norm_num; ring

theorem exercise_6_3_3_b (x : ℝ) : Tendsto (fun n => deriv (bump n) x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  simp_rw [(bumpD _ _).deriv]
  by_cases p : x = 0
  · simp [p]
  rw [if_neg p]
  have t : Tendsto (fun n : ℕ => 1/(1+n*x^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero p)))
  have u := ((t.pow 2).const_mul 2).sub t
  norm_num at u
  exact u.congr fun n => by field_simp; ring
abbrev BumpDerivative := @exercise_6_3_3_b

end Abbott.UnderstandingAnalysis.Chapter06
