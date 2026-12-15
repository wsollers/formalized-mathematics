import Bartle.RealAnalysis.Chapter08.Supremum

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03 Real
open scoped Classical
variable {x a b c L : ℝ} {n : ℕ} {u f : ℝ → ℝ} {D : Set ℝ}

abbrev zoom (u : ℝ → ℝ) : Family := fun n x => u (n*x)
abbrev ratio (t : ℝ) := t/(1+t)
abbrev bell (t : ℝ) := t/(1+t^2)
abbrev ripple (t : ℝ) := sin t/(1+t)
abbrev damping (t : ℝ) := exp (-t)
abbrev jump (x : ℝ) : ℝ := if x = 0 then 0 else 1
abbrev threshold (x : ℝ) : ℝ := if x < 1 then 0 else if x = 1 then 1/2 else 1
abbrev origin (x : ℝ) : ℝ := if x = 0 then 1 else 0
abbrev angular (x : ℝ) := π/2*Real.sign x

private theorem evaluation_eq (F : Family) (x : ℝ) : p239_l35 F x = fun n => F n x := rfl

lemma dilate (h : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)*a) atTop atTop :=
  (tendsto_mul_const_atTop_of_pos h).mpr tendsto_natCast_atTop_atTop

lemma zoomAway (h : Tendsto u atTop (𝓝 L)) (p : 0 < a) (w : ∀ x > 0, f x = L) :
    UniformLimit (zoom u) f (Ici a) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε q
  obtain ⟨M,m⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε q)
  filter_upwards [(dilate p).eventually (eventually_ge_atTop M)] with n hn x hx
  rw [w x (p.trans_le hx),dist_comm]
  exact m _ (hn.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)))

lemma zoomFails (p : 0 < c) (s : Ioi 0 ⊆ D) (w : ∀ x > 0, f x = L) (d : u c ≠ L) :
    ¬ UniformLimit (zoom u) f D := by
  apply moving (abs_pos.mpr (sub_ne_zero.mpr d)) (fun n => c/n)
  intro n hn
  have t : 0 < c/(n:ℝ) := by positivity
  refine ⟨s t,?_⟩
  rw [w _ t,zoom,mul_div_cancel₀ _ (by positivity)]

theorem hint_8_1_1 (p : 1 ≤ n) (h : 0 ≤ x) :
    0 ≤ x/(x+n) ∧ x/(x+n) ≤ x/n :=
  ⟨by positivity,div_le_div_of_nonneg_left h (by positivity) (by linarith)⟩
abbrev FirstFractionSandwich := @hint_8_1_1

theorem exercise_8_1_1 : Pointwise (fun n x => x/(x+n)) (fun _ => 0) (Ici 0) := by
  intro x hx
  exact smallError (exercise_3_1_4 x) ((eventually_ge_atTop 1).mono fun n hn => by
    simp only [evaluation_eq,sub_zero,abs_of_nonneg (hint_8_1_1 hn hx).1]
    exact (hint_8_1_1 hn hx).2)
abbrev FirstFractionLimit := @exercise_8_1_1

theorem exercise_8_1_2 : Pointwise (zoom bell) (fun _ => 0) univ := by
  intro x _
  by_cases h : x = 0
  · simp [h,evaluation_eq,zoom,bell,Lim]
  apply smallError (exercise_3_1_4 (1/|x|))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p := abs_pos.mpr h
  simp only [evaluation_eq,zoom,bell,sub_zero,abs_div,abs_of_pos (show 0 < 1+((n:ℝ)*x)^2 by positivity),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  field_simp
  nlinarith [sq_abs x,congrArg (fun t : ℝ => (n:ℝ)^2*t) (sq_abs x)]
abbrev BellPointwiseDecay := @exercise_8_1_2

lemma ratioError (h : 0 ≤ x) : |ratio x - 1| = 1/(1+x) := by
  rw [show ratio x - 1 = -(1/(1+x)) by unfold ratio; field_simp; ring,
    abs_neg,abs_of_pos (by positivity)]

theorem hint_8_1_3 (p : 1 ≤ n) (h : 0 < x) :
    |zoom ratio n x - 1| < 1/(n*x) := by
  rw [zoom,ratioError (by positivity)]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
abbrev RatioStrictError := @hint_8_1_3

lemma ratioTop : Tendsto ratio atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [eventually_gt_atTop (1/ε)] with t ht
  have q : 0 < t := (by positivity : 0 < 1/ε).trans ht
  rw [Real.dist_eq,ratioError q.le,div_lt_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ p).mp ht]

theorem exercise_8_1_3 : Pointwise (zoom ratio) jump (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
  · subst x; simp [jump,evaluation_eq,zoom,ratio,Lim]
  rw [show jump x = 1 by simp [jump,h.ne']]
  exact ratioTop.comp (dilate h)
abbrev RatioJumpLimit := @exercise_8_1_3

theorem exercise_8_1_4 : Pointwise (fun n x => ratio (x^n)) threshold (Ici 0) := by
  intro x hx
  rcases lt_trichotomy x 1 with h|h|h
  · have q := tendsto_pow_atTop_nhds_zero_of_lt_one hx h
    simpa [threshold,h,evaluation_eq,ratio,Lim,Pi.div_def] using q.div (q.const_add 1) (by norm_num)
  · subst x; norm_num [threshold,evaluation_eq,ratio,Lim]
  rw [show threshold x = 1 by simp [threshold,h.not_gt,h.ne']]
  exact ratioTop.comp (tendsto_pow_atTop_atTop_of_one_lt h)
abbrev PowerFractionThreshold := @exercise_8_1_4

theorem hint_8_1_5 (p : 1 ≤ n) (h : 0 < x) :
    |zoom ripple n x| ≤ 1/(n*x) := by
  rw [zoom,ripple,abs_div,abs_of_pos (show 0 < 1+(n:ℝ)*x by positivity)]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
abbrev RippleTailBound := @hint_8_1_5

theorem exercise_8_1_5 : Pointwise (zoom ripple) (fun _ => 0) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
  · subst x; simp [evaluation_eq,zoom,ripple,Lim]
  apply smallError (exercise_3_1_4 (1/x))
  filter_upwards [eventually_ge_atTop 1] with n p
  rw [sub_zero,show 1/x/(n:ℝ) = 1/(n*x) by ring]
  exact hint_8_1_5 p h
abbrev RipplePointwiseDecay := @exercise_8_1_5

theorem exercise_8_1_6 : Pointwise (zoom arctan) angular univ := by
  intro x _
  rcases lt_trichotomy x 0 with h|h|h
  · rw [angular,Real.sign_of_neg h,mul_neg_one]
    exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_mul_const_atBot_of_neg h).mpr tendsto_natCast_atTop_atTop)
  · subst x; simp [angular,evaluation_eq,zoom,Lim]
  rw [angular,Real.sign_of_pos h,mul_one]
  exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (dilate h)
abbrev ArctangentSignLimit := @exercise_8_1_6

theorem hint_8_1_7 (h : 0 < x) : 0 < exp (-x) ∧ exp (-x) < 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
abbrev ExponentialBaseRange := @hint_8_1_7

theorem exercise_8_1_7 : Pointwise (zoom damping) origin (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
  · subst x; simp [origin,evaluation_eq,zoom,damping,Lim]
  rw [origin,if_neg h.ne']
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (dilate h))
abbrev ExponentialOriginLimit := @exercise_8_1_7

theorem exercise_8_1_8 : Pointwise (fun n x => x*zoom damping n x) (fun _ => 0) (Ici 0) := by
  intro x hx
  by_cases e : x = 0 <;> simpa [origin,evaluation_eq,e] using (exercise_8_1_7 x hx).const_mul x
abbrev DampedIdentityLimit := @exercise_8_1_8

theorem hint_8_1_9 (n : ℕ) (x : ℝ) :
    0 ≤ x^2*zoom damping n x ∧ x^2*zoom damping n x = x^2*exp (-x)^n := by
  unfold zoom damping
  exact ⟨by positivity,by rw [← exp_nat_mul,mul_neg]⟩
abbrev DampedSquarePower := @hint_8_1_9

theorem exercise_8_1_9_a : Pointwise (fun n x => x^2*zoom damping n x) (fun _ => 0) (Ici 0) := by
  intro x hx
  simpa using (exercise_8_1_8 x hx).const_mul x |>.congr' (Eventually.of_forall fun n =>
    show x*(x*zoom damping n x) = x^2*zoom damping n x by ring)
abbrev DampedSquareLimit := @exercise_8_1_9_a

abbrev pulse (x : ℝ) := x^2*exp (-x)
theorem exercise_8_1_9_b : Pointwise (zoom pulse) (fun _ => 0) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
  · subst x; simp [zoom,pulse,evaluation_eq,Lim]
  exact (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (dilate h)
abbrev MovingPulseLimit := @exercise_8_1_9_b

theorem exercise_8_1_10 (x : ℝ) :
    Lim (fun n => cos (π*x)^(2*n)) (if ∃ z : ℤ, x = z then 1 else 0) := by
  simp_rw [pow_mul]
  split
  · next h =>
    obtain ⟨z,rfl⟩ := h
    have a := sin_sq_add_cos_sq ((z:ℝ)*π)
    rw [sin_int_mul_pi,zero_pow (by decide : 2 ≠ 0),zero_add] at a
    simp [mul_comm π,a,Lim]
  · next h =>
    have p : sin (π*x) ≠ 0 := by
      intro t
      obtain ⟨z,hz⟩ := sin_eq_zero_iff.mp t
      exact h ⟨z,mul_right_cancel₀ pi_ne_zero (by rw [hz,mul_comm x])⟩
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (by nlinarith [sin_sq_add_cos_sq (π*x),sq_pos_of_ne_zero p])
abbrev CosineIntegerDetector := @exercise_8_1_10

theorem hint_8_1_11 (p : 1 ≤ n) (h : x ∈ Icc 0 a) :
    |x/(x+n)| ≤ a/n ∧ (n:ℝ)/(n+n) = 1/2 := by
  rw [abs_of_nonneg (hint_8_1_1 p h.1).1]
  exact ⟨(hint_8_1_1 p h.1).2.trans (by gcongr; exact h.2),by field_simp; ring⟩
abbrev FractionHalfAtIndex := @hint_8_1_11

theorem exercise_8_1_11 (h : 0 < a) :
    UniformLimit (fun n x => x/(x+n)) (fun _ => 0) (Icc 0 a) ∧
    ¬ UniformLimit (fun n x => x/(x+n)) (fun _ => 0) (Ici 0) := by
  refine ⟨majorize (exercise_3_1_4 a) ((eventually_ge_atTop 1).mono fun n p x hx => by
    rw [sub_zero]; exact (hint_8_1_11 p hx).1),moving (show (0:ℝ) < 1/2 by norm_num)
      (fun n => n) fun n p => ⟨mem_Ici.mpr (Nat.cast_nonneg n),?_⟩⟩
  norm_num [(hint_8_1_11 p (left_mem_Icc.mpr h.le)).2]
abbrev FractionUniformOnSegments := @exercise_8_1_11

theorem exercise_8_1_12 (h : 0 < a) :
    UniformLimit (zoom bell) (fun _ => 0) (Ici a) ∧ ¬ UniformLimit (zoom bell) (fun _ => 0) (Ici 0) := by
  refine ⟨majorize (exercise_3_1_4 (1/a)) ?_,
    zoomFails one_pos Ioi_subset_Ici_self (L := 0) (by simp) (by norm_num [bell])⟩
  filter_upwards [eventually_ge_atTop 1] with n p x hx
  have t := h.trans_le hx
  rw [zoom,bell,sub_zero,abs_of_pos (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show a ≤ x from hx) (show 0 ≤ (n:ℝ)^2*x by positivity)]
abbrev BellUniformAway := @exercise_8_1_12

theorem exercise_8_1_13 (h : 0 < a) :
    UniformLimit (zoom ratio) jump (Ici a) ∧ ¬ UniformLimit (zoom ratio) jump (Ici 0) := by
  have w : ∀ x > 0, jump x = 1 := fun x p => if_neg p.ne'
  exact ⟨zoomAway ratioTop h w,zoomFails one_pos Ioi_subset_Ici_self w (by norm_num [ratio])⟩
abbrev RatioUniformAway := @exercise_8_1_13

theorem hint_8_1_14 (p : 1 ≤ n) (h : x ∈ Icc 0 b) :
    |ratio (x^n)| ≤ b^n ∧ ratio (halfRoot n ^ n) = 1/3 := by
  have t := pow_nonneg h.1 n
  rw [ratio,abs_of_nonneg (by positivity)]
  exact ⟨(div_le_self t (by linarith)).trans (pow_le_pow_left₀ h.1 h.2 _),
    by norm_num [ratio,(halfRoot_spec n p).2.1]⟩
abbrev PowerRatioThirdHeight := @hint_8_1_14

theorem exercise_8_1_14 (p : 0 < b) (q : b < 1) :
    UniformLimit (fun n x => ratio (x^n)) threshold (Icc 0 b) ∧
    ¬ UniformLimit (fun n x => ratio (x^n)) threshold (Icc 0 1) := by
  refine ⟨majorize (tendsto_pow_atTop_nhds_zero_of_lt_one p.le q) ?_,
    moving (show (0:ℝ) < 1/3 by norm_num) halfRoot fun n hn => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn x hx
    simp only [threshold,if_pos (hx.2.trans_lt q),sub_zero]
    exact (hint_8_1_14 hn hx).1
  have h := (halfRoot_spec n hn).1
  exact ⟨Ioo_subset_Icc_self h,by norm_num [threshold,h.2,(hint_8_1_14 hn (left_mem_Icc.mpr p.le)).2]⟩
abbrev PowerRatioAwayFromThreshold := @exercise_8_1_14

theorem hint_8_1_15 (p : 1 ≤ n) (h : 0 < a) (l : a ≤ x) :
    |zoom ripple n x| ≤ 1/(n*a) ∧ zoom ripple n (1/n) = 1/2*sin 1 ∧ 0 < 1/2*sin 1 := by
  refine ⟨(hint_8_1_5 p (h.trans_le l)).trans (one_div_le_one_div_of_le (by positivity)
    (by gcongr)),?_,mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three]))⟩
  rw [zoom,ripple,mul_one_div,div_self (by positivity)]; ring
abbrev RippleMovingValue := @hint_8_1_15

theorem exercise_8_1_15 (h : 0 < a) :
    UniformLimit (zoom ripple) (fun _ => 0) (Ici a) ∧
    ¬ UniformLimit (zoom ripple) (fun _ => 0) (Ici 0) ∧
    ¬ UniformLimit (zoom ripple) (fun _ => 0) (Ioi 0) := by
  have v : ¬ UniformLimit (zoom ripple) (fun _ => 0) (Ioi 0) := by
    apply moving (hint_8_1_15 (n := 1) le_rfl h le_rfl).2.2 (fun n => 1/n)
    intro n p
    refine ⟨by show (0:ℝ) < 1/n; positivity,?_⟩
    rw [sub_zero,(hint_8_1_15 p h le_rfl).2.1]; exact le_abs_self _
  refine ⟨majorize (exercise_3_1_4 (1/a)) ?_,fun u => v (u.mono Ioi_subset_Ici_self),v⟩
  filter_upwards [eventually_ge_atTop 1] with n p x hx
  rw [sub_zero,show 1/a/(n:ℝ) = 1/(n*a) by ring]
  exact (hint_8_1_15 p h hx).1
abbrev RippleUniformAway := @exercise_8_1_15

theorem exercise_8_1_16 (h : 0 < a) :
    UniformLimit (zoom arctan) angular (Ici a) ∧ ¬ UniformLimit (zoom arctan) angular (Ioi 0) := by
  have w : ∀ x > 0, angular x = π/2 := fun x p => by simp [angular,Real.sign_of_pos p]
  exact ⟨zoomAway (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) h w,
    zoomFails one_pos Subset.rfl w (arctan_lt_pi_div_two 1).ne⟩
abbrev ArctangentUniformAway := @exercise_8_1_16

theorem exercise_8_1_17 (h : 0 < a) :
    UniformLimit (zoom damping) origin (Ici a) ∧ ¬ UniformLimit (zoom damping) origin (Ici 0) := by
  have w : ∀ x > 0, origin x = 0 := fun x p => if_neg p.ne'
  exact ⟨zoomAway (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) h w,
    zoomFails one_pos Ioi_subset_Ici_self w (exp_pos _).ne'⟩
abbrev DampingUniformAway := @exercise_8_1_17

end
end Bartle.RealAnalysis.Chapter08
