import Zorich.MathematicalAnalysis1.Chapter06.Averages
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real Filter Topology MeasureTheory intervalIntegral
variable {a b T : ℝ} {f g : ℝ → ℝ}

lemma grid_limit (h : ContinuousOn f (Icc a (a+1))) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f (a+(i+1:ℝ)/n)*(1/n))
      atTop (𝓝 (∫ x in a..a+1, f x)) := by
  have H := (bridge (corollary_6_1_1 (by linarith : a < a+1) h)).2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,k⟩ := H ε he
  filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hd)] with n hn hδ
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  let p : Division a (a+1) := ⟨n,hn,fun i => a+i/n,by simp,by simp [pos.ne'],
    fun i _ => add_lt_add_right (div_lt_div_of_pos_right (by push_cast; linarith) pos) _⟩
  let q : Tagged a (a+1) := ⟨p,fun i => p.x (i+1),fun i hi => right_mem_Icc.mpr (p.inc i hi).le⟩
  have w (i) : dx p i = 1/n := by dsimp [p,dx]; push_cast; ring
  have L := k q ((Finset.sup'_lt_iff _).mpr fun i _ => by change dx p i < δ; rwa [w])
  rw [Real.dist_eq,abs_sub_comm]
  simpa [definition_6_1_3,q,w,show ∀ j, p.x j = a+j/n from fun _ => rfl] using L

-- 392:12-17 exercise ReciprocalGrid | Right endpoints on [1,2] give one half.
theorem exercise_6_3_1_a :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (n:ℝ)/(n+i+1:ℝ)^2) atTop (𝓝 (1/2)) := by
  have D (t : ℝ) (ht : t ∈ uIcc 1 (1+1:ℝ)) :
      HasDerivAt (fun u : ℝ => -u⁻¹) (1/t^2) t := by
    have ne : t ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < min 1 (1+1)) ht.1).ne'
    simpa [div_eq_mul_inv,Pi.inv_def,Pi.neg_def] using ((hasDerivAt_id' t).inv ne).neg
  have c : ContinuousOn (fun t : ℝ => 1/t^2) (Icc 1 (1+1)) :=
    continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (by linarith [ht.1]))
  have L := grid_limit c
  rw [integral_eq_sub_of_hasDerivAt D (c.intervalIntegrable_of_Icc (by norm_num))] at L
  norm_num at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply Finset.sum_congr rfl
  intro i _
  have : 0 < (n:ℝ) := by positivity
  field_simp; ring

-- 392:18-20 exercise PowerGrid | α=0 includes the first positive grid value, not an extra zero term.
theorem exercise_6_3_1_b {α : ℝ} (h : 0 ≤ α) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (i+1:ℝ)^α)/(n:ℝ)^(α+1))
      atTop (𝓝 (1/(α+1))) := by
  have L := grid_limit (a := 0) (f := fun t => t^α)
    ((continuous_id.rpow_const fun _ => Or.inr h).continuousOn)
  rw [integral_rpow (.inl (by linarith : -1 < α)),zero_add,one_rpow,zero_rpow (by linarith),sub_zero] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have p : 0 < (n:ℝ) := by positivity
  rw [zero_add,Real.div_rpow (by positivity) p.le,Real.rpow_add p,Real.rpow_one]; ring

-- 392:21-22 exercise OpenPrimitive | Choose any base point, for example the midpoint.
theorem exercise_6_3_2_a (hab : a < b) (c : ContinuousOn f (Ioo a b)) :
    ∃ F, Chapter05.definition_5_7_1 (Ioo a b) F f :=
  ⟨_,Chapter05.p327_l36 ordConnected_Ioo (show (a+b)/2 ∈ Ioo a b from
    ⟨by linarith,by linarith⟩) c⟩

-- 392:23-24 exercise DifferenceIncreasing | Add a linear map of slope bounding the absolute derivative.
theorem exercise_6_3_2_b (h : Chapter05.definition_5_7_1 (Icc a b) f g)
    (c : ContinuousOn g (Icc a b)) :
    ∃ u v : ℝ → ℝ, MonotoneOn u (Icc a b) ∧ MonotoneOn v (Icc a b) ∧ f = u-v := by
  obtain ⟨K,B⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  let M := max 0 K
  refine ⟨fun t => f t+M*t,fun t => M*t,?_,fun _ _ _ _ l =>
    mul_le_mul_of_nonneg_left l (le_max_left _ _),by ext; simp⟩
  intro x hx y hy l
  rcases l.eq_or_lt with rfl|l
  · exact le_rfl
  have sub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f g l
    (fun t ht => (h t (sub ht)).continuousWithinAt.mono sub)
    (fun t ht => ((h t (sub (Ioo_subset_Icc_self ht))).mono sub).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have bnd := (B z (sub (Ioo_subset_Icc_self hz))).trans (le_max_right 0 K)
  rw [Real.norm_eq_abs] at bnd
  nlinarith [(eq_div_iff (sub_pos.mpr l).ne').mp e,
    mul_nonneg (show 0 ≤ g z+M by linarith [(abs_le.mp bnd).1]) (sub_pos.mpr l).le]

-- 375:86-88 hint SmoothWeightReduction | Footnote 4 for Exercise 6.3.3. The accumulation F has derivative f almost everywhere; absolute continuity suffices for the parts identity.
theorem p375_l86 (h : Proper f a b) (D : ContDiffOn ℝ 1 g (Icc a b)) :
    (∫ t in a..b, f t*g t) = p380_l77 f a b*g b-
      ∫ t in a..b, p380_l77 f a t*derivWithin g (Icc a b) t := by
  have G : AbsolutelyContinuousOnInterval g a b :=
    (show ContDiffOn ℝ 1 g (uIcc a b) by rwa [uIcc_of_le h.1.le]).absolutelyContinuousOnInterval
  have U := (bridge h).1
  have F : AbsolutelyContinuousOnInterval (p380_l77 f a) a b :=
    U.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have L : (∫ t in a..b, f t*g t) = ∫ t in a..b, deriv (p380_l77 f a) t*g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [U.ae_hasDerivAt_integral] with t ht hx
    rw [show deriv (p380_l77 f a) t = f t from
      (ht (uIoc_subset_uIcc hx) a left_mem_uIcc).deriv]
  have R : (∫ t in a..b, p380_l77 f a t*derivWithin g (Icc a b) t) =
      ∫ t in a..b, p380_l77 f a t*deriv g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume b] with t ht hx
    rw [uIoc_of_le h.1.le] at hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (hx.2.lt_of_ne ht))]
  rw [L,R,F.integral_mul_deriv_eq_deriv_mul G,show p380_l77 f a a = 0 by simp [p380_l77]]
  ring

-- 392:25-27 exercise FirstMeanToSecond | Use F as the first factor and the fixed-sign relative derivative of the smooth weight as the second.
theorem exercise_6_3_3 (h : Proper f a b) (D : ContDiffOn ℝ 1 g (Icc a b))
    (u : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)) :
    ∃ x ∈ Icc a b, (∫ t in a..b, f t*g t) =
      g a*(∫ t in a..x, f t) + g b*(∫ t in x..b, f t) := by
  let d := derivWithin g (Icc a b)
  have C : ContinuousOn d (Icc a b) := D.continuousOn_derivWithin (uniqueDiffOn_Icc h.1) (by decide)
  have S : (∀ t ∈ Icc a b, 0 ≤ d t) ∨ (∀ t ∈ Icc a b, d t ≤ 0) :=
    u.imp (fun m _ _ => m.derivWithin_nonneg) (fun m _ _ => m.derivWithin_nonpos)
  obtain ⟨y,_,E,H⟩ := theorem_6_2_5 (corollary_6_1_1 h.1 (lemma_6_2_3 h)) (corollary_6_1_1 h.1 C) S
  obtain ⟨x,hx,rfl⟩ := H (lemma_6_2_3 h)
  have K : (∫ t in a..b, d t) = g b-g a :=
    integral_eq_sub_of_hasDerivAt_of_le h.1.le D.continuousOn (fun t ht =>
      ((D.differentiableOn (by decide) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)) (C.intervalIntegrable_of_Icc h.1.le)
  rw [K] at E
  refine ⟨x,hx,?_⟩
  rw [p375_l86 h D]; unfold p380_l77
  have eq := p372_l06 h a (left_mem_Icc.mpr h.1.le) x hx b (right_mem_Icc.mpr h.1.le)
  dsimp only at eq; rw [E,eq]
  ring
-- 392:28-30 exercise UniformAverage | Use uniform continuity on the larger interval, not on the original segment alone.
theorem exercise_6_3_4 (h : Continuous f) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, |example_6_3_6 f δ x-f x| < ε := by
  obtain ⟨d,hd,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (h.continuousOn : ContinuousOn f (Icc (a-1) (b+1)))) ε he
  have p : 0 < min 1 (d/2) := by positivity
  refine ⟨_,p,fun x hx => ?_⟩
  obtain ⟨t,ht,e⟩ := p392_l04 h p x
  have s := abs_le.mp (ht.trans (min_le_left _ _))
  rw [e,← Real.dist_eq]
  exact u _ ⟨by linarith [hx.1],by linarith [hx.2]⟩ _
    ⟨by linarith [hx.1],by linarith [hx.2]⟩ (by rw [Real.dist_eq]; linarith [ht.trans (min_le_right _ _)])

-- 392:31-37 exercise ExponentialPrimitive | For t≥T>1 the derivative of eᵗ/t lies between (1−1/T)eᵗ/t and eᵗ/t. The fixed initial integral disappears after division.
theorem exercise_6_3_5 :
    Tendsto (fun x : ℝ => (∫ t in (1:ℝ)..x^2, exp t/t)/(exp (x^2)/x^2)) atTop (𝓝 1) := by
  let F := fun t : ℝ => exp t/t
  let d := fun t => F t*(1-1/t)
  have P : Tendsto F atTop atTop := by simpa [F] using tendsto_exp_div_pow_atTop 1
  suffices H : Tendsto (fun y => (∫ t in (1:ℝ)..y, F t)/F y) atTop (𝓝 1) from
    H.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have C {u v : ℝ} (h : 0 < u) : ContinuousOn F (Icc u v) :=
    continuous_exp.continuousOn.div continuousOn_id (fun _ ht => (h.trans_le ht.1).ne')
  have B {T y : ℝ} (q : 1 < T) (p : T ≤ y) :
      let J := ∫ t in (1:ℝ)..T, F t
      let I := ∫ t in (1:ℝ)..y, F t
      F y-F T ≤ I-J ∧ (1-1/T)*(I-J) ≤ F y-F T := by
    have t := zero_lt_one.trans q
    have A := (C t).intervalIntegrable_of_Icc (μ := volume) p
    have D : ContinuousOn d (Icc T y) := (C t).mul
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun _ hx => (t.trans_le hx.1).ne')))
    have U := D.intervalIntegrable_of_Icc (μ := volume) p
    have V : (∫ x in T..y, d x) = F y-F T := by
      apply integral_eq_sub_of_hasDerivAt_of_le p (C t) _ U
      intro x hx
      have z := t.trans hx.1
      convert (hasDerivAt_exp x).div (hasDerivAt_id' x) z.ne' using 1 <;> try rfl
      unfold d F; field_simp <;> ring
    have E := integral_add_adjacent_intervals ((C zero_lt_one).intervalIntegrable_of_Icc q.le) A
    have L := intervalIntegral.integral_mono_on p U A fun x hx =>
      mul_le_of_le_one_right (show 0 ≤ F x from div_nonneg (exp_pos _).le (t.trans_le hx.1).le)
        (sub_le_self (1:ℝ) (one_div_nonneg.mpr (t.trans_le hx.1).le))
    have K := intervalIntegral.integral_mono_on p (A.const_mul (1-1/T)) U fun x hx => by
      change (1-1/T)*F x ≤ F x*(1-1/x)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (one_div_le_one_div_of_le t hx.1) _) (div_nonneg (exp_pos _).le (t.trans_le hx.1).le)
    rw [intervalIntegral.integral_const_mul] at K
    dsimp only; rw [← E,add_sub_cancel_left,← V]; exact ⟨L,K⟩
  apply tendsto_order.mpr; constructor
  · intro l hl
    have Q := (tendsto_const_nhds (x := F 2-(∫ t in (1:ℝ)..2, F t))).div_atTop P
    filter_upwards [eventually_ge_atTop (2:ℝ),Q.eventually (gt_mem_nhds (sub_pos.mpr hl))]
      with y hy hq
    have z : 0 < F y := div_pos (exp_pos _) (by linarith)
    rw [lt_div_iff₀ z]; nlinarith [(div_lt_iff₀ z).mp hq,(B (by norm_num) hy).1]
  intro l hl
  obtain ⟨T,hT,ht⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_const_nhds (x := l)).div_atTop tendsto_id |>.eventually (gt_mem_nhds (sub_pos.mpr hl)))).exists
  have p : 0 < T := by linarith
  change l/T < l-1 at ht
  have A : 0 < (1-1/T)*l-1 := by rw [sub_mul,one_mul,one_div,inv_mul_eq_div]; linarith
  have Q := (tendsto_const_nhds (x := (1-1/T)*(∫ t in (1:ℝ)..T, F t)-F T)).div_atTop P
  filter_upwards [eventually_ge_atTop T,Q.eventually (gt_mem_nhds A)] with y hy hq
  have z : 0 < F y := div_pos (exp_pos _) (p.trans_le hy)
  have W := (B hT hy).2
  have M : 0 < 1-1/T := sub_pos.mpr ((div_lt_one p).mpr hT)
  apply (div_lt_iff₀ z).mpr
  apply lt_of_mul_lt_mul_left _ M.le
  nlinarith [(div_lt_iff₀ z).mp hq]

-- 392:55-61 exercise LinearDrift | Subtract the period integral divided by the nonzero period times x.
theorem exercise_6_3_7 (h : OnCompacts f) (e : Function.Periodic f T) (t : T ≠ 0) (a : ℝ) :
    ∃ m : ℝ, ∃ u : ℝ → ℝ, Function.Periodic u T ∧ ∀ x, p380_l77 f a x = m*x+u x := by
  let m := (∫ x in (0:ℝ)..T, f x)/T
  refine ⟨m,fun x => p380_l77 f a x-m*x,?_,by intro; ring⟩
  intro x
  unfold p380_l77; dsimp only
  rw [← integral_add_adjacent_intervals (ordinary (h a x)) (ordinary (h x (x+T))),
    example_6_3_4 h e,mul_add,show m*T = _ from div_mul_cancel₀ _ t]
  ring

-- 393:15-23 open exercise_6_3_8_b | With exponent n the mean is the previous moment; the angle substitution adds one to the exponent.

-- 395:9-15 exercise UnitIntervalRemainder | Substitute t=a+hu in the integral remainder, with n+1 the positive order and g the final derivative.
theorem exercise_6_3_10_a (g : ℝ → ℝ) (n : ℕ) (h a : ℝ) :
    (∫ t in a..a+h, (a+h-t)^n*g t)/n.factorial =
      h^(n+1)/n.factorial * ∫ u in (0:ℝ)..1, g (a+u*h)*(1-u)^n := by
  have e := smul_integral_comp_add_mul (a := 0) (b := 1) (fun t => (a+h-t)^n*g t) h a
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul] at e
  rw [← e,pow_succ]
  have E (t : ℝ) : (a+h-(a+h*t))^n*g (a+h*t) = h^n*(g (a+t*h)*(1-t)^n) := by
    rw [show a+h-(a+h*t) = h*(1-t) by ring,mul_pow]; ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul]; ring

-- 395:16-20 exercise RootRemainder | Substitute t=(1−u)^(n+1) in the smooth direction. No derivative of the inverse power is needed at zero.
theorem exercise_6_3_10_b (g : ℝ → ℝ) (n : ℕ) (h a : ℝ) (C : ContinuousOn g (uIcc a (a+h))) :
    (∫ t in a..a+h, (a+h-t)^n*g t)/n.factorial =
      h^(n+1)/(n+1).factorial * ∫ t in (0:ℝ)..1, g (a+h-h*t^(((n+1:ℕ):ℝ)⁻¹)) := by
  let φ := fun u : ℝ => (1-u)^(n+1)
  let d := fun u : ℝ => -((n+1:ℕ):ℝ)*(1-u)^n
  let F := fun t : ℝ => g (a+h-h*t^(((n+1:ℕ):ℝ)⁻¹))
  have D (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) : HasDerivAt φ (d u) u := by
    convert ((hasDerivAt_id' u).const_sub 1).pow (n+1) using 1 <;> try rfl
    simp [d]; ring
  have M (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : (φ u)^(((n+1:ℕ):ℝ)⁻¹) = 1-u := by
    rw [uIcc_of_le zero_le_one] at hu
    exact pow_rpow_inv_natCast (sub_nonneg.mpr hu.2) (Nat.succ_ne_zero _)
  have U : ContinuousOn F (φ '' uIcc (0:ℝ) 1) := by
    apply C.comp (f := fun t : ℝ => a+h-h*t^(((n+1:ℕ):ℝ)⁻¹)) (by
      apply Continuous.continuousOn
      exact continuous_const.sub (continuous_const.mul
        (continuous_id.rpow_const (fun _ => Or.inr (by positivity)))))
    rintro _ ⟨u,hu,rfl⟩
    dsimp only
    rw [M u hu,show a+h-h*(1-u) = a+u*h by ring]
    rw [uIcc_of_le zero_le_one] at hu
    rcases le_total 0 h with l|l
    · rw [uIcc_of_le (by linarith)]; constructor <;> nlinarith [hu.1,hu.2]
    rw [uIcc_of_ge (by linarith)]; constructor <;> nlinarith [hu.1,hu.2]
  have E := integral_comp_mul_deriv' D (by unfold d; fun_prop) U
  have V : EqOn (fun t => (F ∘ φ) t*d t)
      (fun t => -((n+1:ℕ):ℝ)*(g (a+t*h)*(1-t)^n)) (uIcc 0 1) := by
    intro t ht; simp only [Function.comp_apply,F,d,M t ht,show a+h-h*(1-t) = a+t*h by ring]; ring
  rw [integral_congr V,intervalIntegral.integral_const_mul,show φ 0 = 1 by simp [φ],
    show φ 1 = 0 by simp [φ],integral_symm 0 1] at E
  rw [exercise_6_3_10_a,Nat.factorial_succ]
  change _ = _ * ∫ t in (0:ℝ)..1, F t
  rw [show (∫ t in (0:ℝ)..1, F t) = ((n+1:ℕ):ℝ)*(∫ t in (0:ℝ)..1, g (a+t*h)*(1-t)^n)
    by linarith]
  push_cast; field_simp <;> simp only [mul_comm h]
abbrev ReciprocalGrid := @exercise_6_3_1_a
abbrev PowerGrid := @exercise_6_3_1_b
abbrev OpenPrimitive := @exercise_6_3_2_a
abbrev DifferenceIncreasing := @exercise_6_3_2_b
abbrev UniformAverage := @exercise_6_3_4
abbrev LinearDrift := @exercise_6_3_7
abbrev UnitIntervalRemainder := @exercise_6_3_10_a
abbrev SmoothWeightReduction := @p375_l86
abbrev FirstMeanToSecond := @exercise_6_3_3
abbrev ExponentialPrimitive := @exercise_6_3_5
abbrev RootRemainder := @exercise_6_3_10_b
end
end Zorich.MathematicalAnalysis1.Chapter06
