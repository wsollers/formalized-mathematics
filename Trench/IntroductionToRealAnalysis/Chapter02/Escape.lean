import Trench.IntroductionToRealAnalysis.Chapter02.Oscillation

/-! §2.1. Escape, parity and changes of scale. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Real Set
variable {a c : ℝ} {F : Filter ℝ} {f : ℝ → ℝ}

theorem noFinite [F.NeBot] (h : Tendsto f F atTop) : ¬ ∃ L, Tendsto f F (𝓝 L) := by
  rintro ⟨L,t⟩
  obtain ⟨x,p,q⟩ := ((h.eventually (eventually_ge_atTop (L+1))).and
    (t.eventually (gt_mem_nhds (show L < L+1 by linarith)))).exists
  exact not_lt.mpr p q

theorem oppositeEscapes (r : Tendsto f (𝓝[>] c) atTop) (l : Tendsto f (𝓝[<] c) atBot) :
    ¬ p052_l03 f (𝓝[≠] c) := by
  rintro (⟨L,t⟩|t|t)
  · exact noFinite r ⟨L,(theorem_2_1_6.mp t).2⟩
  · obtain ⟨x,p,q⟩ := ((l.eventually (eventually_le_atBot 0)).and
      ((theorem_2_1_6.mp t).1.eventually (eventually_ge_atTop 1))).exists
    linarith
  · obtain ⟨x,p,q⟩ := ((r.eventually (eventually_ge_atTop 1)).and
      ((theorem_2_1_6.mp t).2.eventually (eventually_le_atBot 0))).exists
    linarith

-- @60:37-38 EvenPowersRightTail
theorem exercise_2_1_24_a {k : ℕ} (p : 0 < k) :
    Tendsto (fun x : ℝ => x^(2*k)) atTop atTop := tendsto_pow_atTop (by omega)

-- @60:39-41 EvenPowersLeftTail
theorem exercise_2_1_24_b {k : ℕ} (p : 0 < k) :
    Tendsto (fun x : ℝ => x^(2*k)) atBot atTop := by
  simpa [Function.comp_def,pow_mul] using (exercise_2_1_24_a p).comp tendsto_neg_atBot_atTop

-- @60:42-43 OddPowersRightTail
theorem exercise_2_1_24_c (k : ℕ) :
    Tendsto (fun x : ℝ => x^(2*k+1)) atTop atTop := tendsto_pow_atTop (by omega)

-- @60:44-47 OddPowersLeftTail
theorem exercise_2_1_24_d (k : ℕ) :
    Tendsto (fun x : ℝ => x^(2*k+1)) atBot atBot := by
  simpa [Function.comp_def,pow_succ,pow_mul] using
    tendsto_neg_atTop_atBot.comp ((exercise_2_1_24_c k).comp tendsto_neg_atBot_atTop)

theorem shiftRight (c : ℝ) : Tendsto (fun x => (x-c)⁻¹) (𝓝[>] c) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((theorem_2_1_6.mp (approach c)).2.sub_const c)
  · filter_upwards [self_mem_nhdsWithin] with x h using mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp h))

theorem shiftLeft (c : ℝ) : Tendsto (fun x => (x-c)⁻¹) (𝓝[<] c) atBot := by
  apply tendsto_inv_nhdsLT_zero.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((theorem_2_1_6.mp (approach c)).1.sub_const c)
  · filter_upwards [self_mem_nhdsWithin] with x h using mem_Iio.mpr (sub_neg.mpr (mem_Iio.mp h))

-- @59:97-101 EvenPoleRight
theorem exercise_2_1_20_e (c : ℝ) {k : ℕ} (p : 0 < k) :
    Tendsto (fun x => 1/(x-c)^(2*k)) (𝓝[>] c) atTop := by
  simpa [Function.comp_def,one_div] using (exercise_2_1_24_a p).comp (shiftRight c)

-- @59:102-106 OddPoleLeft
theorem exercise_2_1_20_f (c : ℝ) (k : ℕ) :
    Tendsto (fun x => 1/(x-c)^(2*k+1)) (𝓝[<] c) atBot := by
  simpa [Function.comp_def,one_div] using (exercise_2_1_24_d k).comp (shiftLeft c)

-- @60:19-22 EvenPoleBothSides
theorem exercise_2_1_22_c (c : ℝ) {k : ℕ} (p : 0 < k) :
    Tendsto (fun x => 1/(x-c)^(2*k)) (𝓝[≠] c) atTop := by
  refine theorem_2_1_6.mpr ⟨?_,exercise_2_1_20_e c p⟩
  simpa [Function.comp_def,one_div] using (exercise_2_1_24_b p).comp (shiftLeft c)

-- @60:23-27 OddPoleDoesNotConverge
theorem exercise_2_1_22_d (c : ℝ) (k : ℕ) :
    ¬ p052_l03 (fun x => 1/(x-c)^(2*k+1)) (𝓝[≠] c) := by
  refine oppositeEscapes ?_ (exercise_2_1_20_f c k)
  simpa [Function.comp_def,one_div] using (exercise_2_1_24_c k).comp (shiftRight c)

-- @59:83-86 CubicPoleRight
theorem exercise_2_1_20_a : Tendsto (fun x : ℝ => 1/x^3) (𝓝[>] 0) atTop := by
  simpa [Function.comp_def,one_div] using (exercise_2_1_24_c 1).comp tendsto_inv_nhdsGT_zero

-- @59:87-89 CubicPoleLeft
theorem exercise_2_1_20_b : Tendsto (fun x : ℝ => 1/x^3) (𝓝[<] 0) atBot := by
  simpa using exercise_2_1_20_f 0 1

-- @60:11-14 CubicPoleBothSides
theorem exercise_2_1_22_a : ¬ p052_l03 (fun x : ℝ => 1/x^3) (𝓝[≠] 0) :=
  oppositeEscapes exercise_2_1_20_a exercise_2_1_20_b

-- @60:15-18 SixthPowerPoleBothSides
theorem exercise_2_1_22_b : Tendsto (fun x : ℝ => 1/x^6) (𝓝[≠] 0) atTop := by
  simpa using exercise_2_1_22_c 0 (show 0 < 3 by decide)

-- @59:90-93 SixthPowerPoleRight
theorem exercise_2_1_20_c : Tendsto (fun x : ℝ => 1/x^6) (𝓝[>] 0) atTop :=
  (theorem_2_1_6.mp exercise_2_1_22_b).2

-- @59:94-96 SixthPowerPoleLeft
theorem exercise_2_1_20_d : Tendsto (fun x : ℝ => 1/x^6) (𝓝[<] 0) atTop :=
  (theorem_2_1_6.mp exercise_2_1_22_b).1

-- @51:37-63 ReciprocalAndPowerEscapes
theorem example_2_1_12 :
    Tendsto (fun x : ℝ => 1/x) (𝓝[<] 0) atBot ∧ Tendsto (fun x : ℝ => 1/x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1/x^2) (𝓝[≠] 0) atTop ∧
    Tendsto (fun x : ℝ => x^2) atTop atTop ∧ Tendsto (fun x : ℝ => x^2) atBot atTop ∧
    Tendsto (fun x : ℝ => x^3) atTop atTop ∧ Tendsto (fun x : ℝ => x^3) atBot atBot := by
  simp only [one_div]
  exact ⟨tendsto_inv_nhdsLT_zero,tendsto_inv_nhdsGT_zero,
    by simpa [one_div] using exercise_2_1_22_c 0 one_pos,exercise_2_1_24_a one_pos,
    exercise_2_1_24_b one_pos,exercise_2_1_24_c 1,exercise_2_1_24_d 1⟩

-- @59:51-58 OneMinusInverseSquareLeft
theorem exercise_2_1_17_a : Tendsto (fun x : ℝ => 1-1/x^2) atBot (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_lt_atBot (-√(1/ε))] with x hx
  have h : 1/ε < x^2 := by nlinarith [sq_sqrt (by positivity : 0 ≤ 1/ε),sqrt_nonneg (1/ε)]
  rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ (lt_trans (by positivity : 0 < 1/ε) h)).mpr (by linarith [(div_lt_iff₀ e).mp h])

-- @59:59-63 AbsoluteLinearRatioLeft
theorem exercise_2_1_17_b : Tendsto (fun x : ℝ => 2*|x|/(1+x)) atBot (𝓝 (-2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_lt_atBot (-1-2/ε)] with x hx
  have h : 2/ε < -(1+x) := by linarith
  have p : 1+x < 0 := by linarith [show 0 < 2/ε by positivity]
  rw [Real.dist_eq,abs_of_neg (by linarith : x < 0),
    show 2*(-x)/(1+x)- -2 = 2/(1+x) by field_simp [p.ne]; ring,
    abs_div,abs_of_neg p,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_lt_iff₀ (neg_pos.mpr p)).mpr (by linarith [(div_lt_iff₀ e).mp h])

-- @59:64-66 SineNoLeftTail
theorem exercise_2_1_17_c : ¬ ∃ l, Tendsto sin atBot (𝓝 l) := by
  rintro ⟨l,h⟩
  exact sinNoTail ⟨-l,by
    have T := (h.comp tendsto_neg_atTop_atBot).neg
    simpa [Function.comp_def,neg_div] using T⟩

-- @50:17-53 ThreeUpperTailBehaviours
theorem example_2_1_11 :
    Tendsto (fun x : ℝ => 1-1/x^2) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => 2*|x|/(1+x)) atTop (𝓝 2) ∧ ¬ ∃ l, Tendsto sin atTop (𝓝 l) := by
  refine ⟨by simpa [one_div] using example_2_1_12.2.2.2.1.inv_tendsto_atTop.const_sub 1,?_,sinNoTail⟩
  have t := (tendsto_const_nhds (x := (2:ℝ))).div
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Pi.div_apply]; rw [abs_of_pos hx]; field_simp <;> ring

-- @59:34-36 ReciprocalQuadraticRight
theorem exercise_2_1_15_a : Tendsto (fun x : ℝ => 1/(x^2+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop (√(1/ε))] with x hx
  have h : 1/ε < x^2+1 := by nlinarith [sq_sqrt (by positivity : 0 ≤ 1/ε),sqrt_nonneg (1/ε)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ e).mp h]

-- @59:37-39 DampedPowerSineRight
theorem exercise_2_1_15_b (p : 0 < a) :
    Tendsto (fun x : ℝ => sin x/|x|^a) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop ((1/ε)^a⁻¹)] with x hx
  have q : 0 < x := lt_trans (by positivity) hx
  have h := (rpow_lt_rpow_iff (by positivity) q.le p).mpr hx
  rw [rpow_inv_rpow (by positivity) p.ne'] at h
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos q,abs_of_pos (rpow_pos_of_pos q a),
    div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ e).mp h,abs_sin_le_one x]

-- @59:40-42 UndampedPowerSineRight
theorem exercise_2_1_15_c (p : a ≤ 0) :
    ¬ ∃ l, Tendsto (fun x : ℝ => sin x/|x|^a) atTop (𝓝 l) := by
  rintro ⟨l,h⟩
  rcases p.eq_or_lt with e|e
  · exact sinNoTail ⟨l,by simpa [e] using h⟩
  obtain ⟨B,b⟩ := localBound h
  have t := (tendsto_rpow_atTop (neg_pos.mpr e)).comp (tendsto_atTop_mono le_abs_self tendsto_id)
  obtain ⟨x,⟨u,v⟩,s⟩ := sineRepeats 1 (by norm_num) _ (b.and (t.eventually (eventually_gt_atTop B)))
  change B < |x|^(-a) at v
  rw [rpow_neg (abs_nonneg x)] at v
  simp only [s,one_div] at u
  exact v.not_ge ((le_abs_self _).trans u)

-- @59:43-43 ExponentialSineRight
theorem exercise_2_1_15_d : Tendsto (fun x : ℝ => exp (-x)*sin x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop (-log ε)] with x hx
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans_lt
    ((exp_lt_exp.mpr (by linarith : -x < log ε)).trans_eq (exp_log e))

-- @59:44-44 NoFullTangentTail
theorem exercise_2_1_15_e : ¬ ∃ l, definition_2_1_7 {x | cos x ≠ 0} tan l := by
  rintro ⟨_,h,_⟩
  obtain ⟨n,e⟩ := ((phase (π/2)).eventually (show ∀ᶠ x in atTop, cos x ≠ 0 from h)).exists
  exact e (by rw [cos_add_nat_mul_two_pi,cos_pi_div_two])

theorem gaussianTail (u : ∀ B : ℝ, ∀ᶠ x in F, B < |x-1|) :
    Tendsto (fun x : ℝ => exp (-(x^2))*exp (2*x)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [u (√|1-log ε|)] with x hx
  have h : -(x^2)+2*x < log ε := by
    nlinarith [sq_sqrt (abs_nonneg (1-log ε)),sqrt_nonneg |1-log ε|,sq_abs (x-1),
      le_abs_self (1-log ε)]
  rw [Real.dist_eq,sub_zero,← exp_add,abs_of_pos (exp_pos _)]
  exact (exp_lt_exp.mpr h).trans_eq (exp_log e)

-- @59:45-45 GaussianRightTail
theorem exercise_2_1_15_f : Tendsto (fun x : ℝ => exp (-(x^2))*exp (2*x)) atTop (𝓝 0) :=
  gaussianTail fun B => (eventually_gt_atTop (B+1)).mono fun x h => by linarith [le_abs_self (x-1)]

-- @59:67-69 ReciprocalQuadraticLeft
theorem exercise_2_1_18_a : Tendsto (fun x : ℝ => 1/(x^2+1)) atBot (𝓝 0) := by
  simpa [Function.comp_def] using exercise_2_1_15_a.comp tendsto_neg_atBot_atTop

-- @59:67-69 DampedPowerSineLeft
theorem exercise_2_1_18_b (p : 0 < a) : Tendsto (fun x : ℝ => sin x/|x|^a) atBot (𝓝 0) := by
  simpa [Function.comp_def,neg_div] using ((exercise_2_1_15_b p).comp tendsto_neg_atBot_atTop).neg

-- @59:67-69 UndampedPowerSineLeft
theorem exercise_2_1_18_c (p : a ≤ 0) :
    ¬ ∃ l, Tendsto (fun x : ℝ => sin x/|x|^a) atBot (𝓝 l) := by
  rintro ⟨l,h⟩
  exact exercise_2_1_15_c p ⟨-l,by
    have T := (h.comp tendsto_neg_atTop_atBot).neg
    simpa [Function.comp_def,neg_div] using T⟩

-- @59:67-69 AmplifiedSineLeft
theorem exercise_2_1_18_d : ¬ ∃ l, Tendsto (fun x => exp (-x)*sin x) atBot (𝓝 l) := by
  rintro ⟨l,h⟩
  obtain ⟨B,b⟩ := localBound h
  obtain ⟨x,⟨v,w⟩,r⟩ := sineRepeats 1 (by norm_num) _
    ((tendsto_neg_atTop_atBot.eventually b).and (eventually_gt_atTop B))
  simp [r,abs_of_pos (exp_pos _)] at v
  linarith [add_one_le_exp x]

-- @59:67-69 NoFullTangentLeftTail
theorem exercise_2_1_18_e : ¬ ∃ l, exercise_2_1_14 {x | cos x ≠ 0} tan l := by
  rintro ⟨_,h,_⟩
  obtain ⟨n,e⟩ := ((tendsto_neg_atTop_atBot.comp (phase (π/2))).eventually
    (show ∀ᶠ x in atBot, cos x ≠ 0 from h)).exists
  exact e (by simp only [Function.comp_apply,cos_neg,cos_add_nat_mul_two_pi,cos_pi_div_two])

-- @59:67-69 GaussianLeftTail
theorem exercise_2_1_18_f : Tendsto (fun x : ℝ => exp (-(x^2))*exp (2*x)) atBot (𝓝 0) :=
  gaussianTail fun B => (eventually_lt_atBot (1-B)).mono fun x h => by linarith [neg_le_abs (x-1)]

-- @60:48-50 RootTimesSineHasNoExtendedLimit
theorem exercise_2_1_24_e : ¬ p052_l03 (fun x => √x*sin x) atTop := by
  have pick (y : ℝ) (h : y ∈ Icc (-1:ℝ) 1) (B : ℝ) (S : Set ℝ) (s : S ∈ atTop) :
      ∃ x ∈ S, B < √x ∧ sin x = y := by
    obtain ⟨x,⟨w,u⟩,e⟩ := sineRepeats y h _ (inter_mem s
      (tendsto_sqrt_atTop.eventually (eventually_gt_atTop B)))
    exact ⟨x,w,u,e⟩
  rintro (⟨l,t⟩|t|t)
  · obtain ⟨B,b⟩ := localBound t
    obtain ⟨x,w,u,e⟩ := pick 1 (by norm_num) B _ b
    simp [e,abs_of_nonneg (sqrt_nonneg x)] at w; linarith
  · obtain ⟨x,w,_,e⟩ := pick 0 (by norm_num) 0 _ (t.eventually (eventually_ge_atTop 1))
    norm_num [e] at w
  · obtain ⟨x,w,_,e⟩ := pick 0 (by norm_num) 0 _ (t.eventually (eventually_le_atBot (-1)))
    norm_num [e] at w

-- @60:51-52 ExponentialEscape
abbrev exercise_2_1_24_f := Real.tendsto_exp_atTop

-- @52:18-57 HyperbolicSineTailsAndExponentialRatio
theorem example_2_1_13 : Tendsto sinh atTop atTop ∧ Tendsto sinh atBot atBot ∧
    Tendsto (fun x => exp (-x)/x) atTop (𝓝 0) := by
  have r : Tendsto sinh atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (2*b+1)),
      tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds zero_lt_one)] with x h k
    rw [sinh_eq]; linarith
  exact ⟨r,by simpa [Function.comp_def] using
    tendsto_neg_atTop_atBot.comp (r.comp tendsto_neg_atBot_atTop),
    by simpa [div_eq_mul_inv] using tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero⟩

-- @52:58-76 ExponentialDifference
theorem example_2_1_14 : Tendsto (fun x => exp (2*x)-exp x) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_exp_atTop
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop 2)] with x hx
  rw [two_mul,exp_add]; nlinarith

-- @53:3-23 LeadingQuadratics
theorem example_2_1_15 :
    Tendsto (fun x : ℝ => (2*x^2-x+1)/(3*x^2+2*x-1)) atTop (𝓝 (2/3)) := by
  have z := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have t := ((z.const_sub 2).add (z.pow 2)).div
    (((z.const_mul 2).const_add 3).sub (z.pow 2)) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hx.ne')]
  congr 1 <;> field_simp <;> ring

-- @61:24-27 CubicOverQuarticRightAtZero
theorem exercise_2_1_31_a :
    Tendsto (fun x : ℝ => (x^3+2*x+3)/(2*x^4+3*x^2+2)) (𝓝[>] 0) (𝓝 (3/2)) := by
  have h : ContinuousAt (fun x : ℝ => (x^3+2*x+3)/(2*x^4+3*x^2+2)) 0 := by fun_prop (disch := norm_num)
  simpa using h.continuousWithinAt (s := Ioi 0) |>.tendsto

-- @61:28-30 CubicOverQuarticLeftAtZero
theorem exercise_2_1_31_b :
    Tendsto (fun x : ℝ => (x^3+2*x+3)/(2*x^4+3*x^2+2)) (𝓝[<] 0) (𝓝 (3/2)) := by
  have h : ContinuousAt (fun x : ℝ => (x^3+2*x+3)/(2*x^4+3*x^2+2)) 0 := by fun_prop (disch := norm_num)
  simpa using h.continuousWithinAt (s := Iio 0) |>.tendsto

-- @61:40-40 QuadraticExponentialDominatesLinear
theorem exercise_2_1_31_e : Tendsto (fun x => exp (x^2)-exp x) atTop atTop := by
  apply tendsto_atTop_mono' _ _ example_2_1_14
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  exact sub_le_sub (exp_le_exp.mpr (by nlinarith)) le_rfl

abbrev EvenPowersRightTail := @exercise_2_1_24_a
abbrev EvenPowersLeftTail := @exercise_2_1_24_b
abbrev OddPowersRightTail := @exercise_2_1_24_c
abbrev OddPowersLeftTail := @exercise_2_1_24_d
abbrev EvenPoleRight := @exercise_2_1_20_e
abbrev OddPoleLeft := @exercise_2_1_20_f
abbrev EvenPoleBothSides := @exercise_2_1_22_c
abbrev OddPoleDoesNotConverge := @exercise_2_1_22_d
abbrev CubicPoleRight := @exercise_2_1_20_a
abbrev CubicPoleLeft := @exercise_2_1_20_b
abbrev CubicPoleBothSides := @exercise_2_1_22_a
abbrev SixthPowerPoleBothSides := @exercise_2_1_22_b
abbrev SixthPowerPoleRight := @exercise_2_1_20_c
abbrev SixthPowerPoleLeft := @exercise_2_1_20_d
abbrev ReciprocalAndPowerEscapes := @example_2_1_12
abbrev OneMinusInverseSquareLeft := @exercise_2_1_17_a
abbrev AbsoluteLinearRatioLeft := @exercise_2_1_17_b
abbrev SineNoLeftTail := @exercise_2_1_17_c
abbrev ThreeUpperTailBehaviours := @example_2_1_11
abbrev ReciprocalQuadraticRight := @exercise_2_1_15_a
abbrev DampedPowerSineRight := @exercise_2_1_15_b
abbrev UndampedPowerSineRight := @exercise_2_1_15_c
abbrev ExponentialSineRight := @exercise_2_1_15_d
abbrev NoFullTangentTail := @exercise_2_1_15_e
abbrev GaussianRightTail := @exercise_2_1_15_f
abbrev ReciprocalQuadraticLeft := @exercise_2_1_18_a
abbrev DampedPowerSineLeft := @exercise_2_1_18_b
abbrev UndampedPowerSineLeft := @exercise_2_1_18_c
abbrev AmplifiedSineLeft := @exercise_2_1_18_d
abbrev NoFullTangentLeftTail := @exercise_2_1_18_e
abbrev GaussianLeftTail := @exercise_2_1_18_f
abbrev RootTimesSineHasNoExtendedLimit := @exercise_2_1_24_e
abbrev ExponentialEscape := @exercise_2_1_24_f
abbrev HyperbolicSineTailsAndExponentialRatio := @example_2_1_13
abbrev ExponentialDifference := @example_2_1_14
abbrev LeadingQuadratics := @example_2_1_15
abbrev CubicOverQuarticRightAtZero := @exercise_2_1_31_a
abbrev CubicOverQuarticLeftAtZero := @exercise_2_1_31_b
abbrev QuadraticExponentialDominatesLinear := @exercise_2_1_31_e

end
end Trench.IntroductionToRealAnalysis.Chapter02
