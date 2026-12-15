import Bartle.RealAnalysis.Chapter03.LimitExercises

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology
variable {u v w : SeqR} {a b c : ℝ}

theorem geometricRatio (p : 0 < a) : Lim (ratio (fun n => a^n)) a := by
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  simp [ratio,pow_succ,mul_div_cancel_left₀ _ (pow_pos p _).ne']

-- 80:7-8 RatioAboveOne
theorem exercise_3_2_17 (p : ∀ n ≥ 1, 0 < u n) (h : Lim (ratio u) a) (e : 1 < a) :
    ¬ definition_3_2_1 u ∧ p066_l32 u := by
  have pa : 0 < a := by linarith
  have inv : Lim (fun n => 1/u n) 0 := by
    refine theorem_3_2_11 (a := 1/a) (fun n hn => one_div_pos.mpr (p n hn)) ?_
      ((div_lt_one pa).mpr e)
    apply ((tendsto_const_nhds (x := (1:ℝ))).div h pa.ne').congr'
    filter_upwards with n
    simp [ratio, Pi.div_apply, div_eq_mul_inv, mul_comm]
  have g : ¬ definition_3_2_1 u := by
    rintro ⟨M,hM,k⟩
    obtain ⟨n,hn,t⟩ := ((eventually_ge_atTop 1).and
      (inv.eventually (gt_mem_nhds (one_div_pos.mpr hM)))).exists
    exact t.not_ge (one_div_le_one_div_of_le (p n hn) ((le_abs_self _).trans (k n hn)))
  exact ⟨g,fun ⟨_,l⟩ => g (theorem_3_2_2 l)⟩

-- 79:94-95 GeometricRatioBelowOne
theorem exercise_3_2_15_a (h : 0 < a) (g : a < 1) :
    Lim (ratio (fun n => a^n)) a ∧ Lim (fun n => a^n) 0 :=
  ⟨geometricRatio h,theorem_3_2_11 (fun _ _ => by positivity) (geometricRatio h) g⟩
-- 79:94-95 CompareBaseWithTwo
theorem exercise_3_2_15_b (h : 1 < b) : let x : SeqR := fun n => b^n/2^n
    Lim (ratio x) (b/2) ∧ (b < 2 → Lim x 0) ∧ (b = 2 → Lim x 1) ∧ (2 < b → p066_l32 x) := by
  intro x
  have hp : 0 < b := by linarith
  have p : ∀ n ≥ 1, 0 < x n := by intros; unfold x; positivity
  have r : Lim (ratio x) (b/2) := by simpa [x,div_pow] using geometricRatio (by positivity : 0 < b/2)
  exact ⟨r,fun e => theorem_3_2_11 p r (by linarith),
    fun e => by simp [x,e,Lim],
    fun e => (exercise_3_2_17 p r (by linarith)).2⟩
-- 79:96-96 IndexOverPowerRatio
theorem exercise_3_2_15_c (h : 1 < b) : Lim (ratio (fun n => (n:ℝ)/b^n)) (1/b) ∧
    Lim (fun n => (n:ℝ)/b^n) 0 := by
  have p : 0 < b := by linarith
  exact ⟨indexRatio p,theorem_3_2_11 (fun n hn => by positivity) (indexRatio p) ((div_lt_one p).mpr h)⟩
-- 79:96-96 EightNinthsRatio
theorem exercise_3_2_15_d : let x : SeqR := fun n => 2^(3*n)/3^(2*n)
    Lim (ratio x) (8/9) ∧ Lim x 0 := by
  intro x
  have e : x = fun n => (8/9:ℝ)^n := by funext n; norm_num [x,pow_mul,div_pow]
  rw [e]
  exact exercise_3_2_15_a (by norm_num) (by norm_num)

-- 80:3-3 UnitRatioConstant
theorem exercise_3_2_16_a : Lim (fun _ => 1) 1 ∧ Lim (ratio (fun _ => 1)) 1 :=
  ⟨tendsto_const_nhds,by simpa [ratio] using geometricRatio one_pos⟩
-- 80:4-5 UnitRatioDivergence
theorem exercise_3_2_16_b : p066_l32 (fun n => n) ∧ Lim (ratio (fun n => n)) 1 :=
  ⟨example_3_2_8_a,by simpa [ratio] using indexRatio (b := 1) one_pos⟩

-- 80:10-11 SquareTimesPower
theorem exercise_3_2_18_a (h : 0 < a) (g : a < 1) : Lim (fun n => (n:ℝ)^2*a^n) 0 := by
  simpa [div_eq_mul_inv] using tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_inv₀ h).mpr g)
-- 80:11-11 PowerOverSquare
theorem exercise_3_2_18_b (h : 1 < b) : p066_l32 (fun n => b^n/(n:ℝ)^2) := by
  have p : 0 < b := by linarith
  apply escapes
  have t := tendsto_pow_const_div_const_pow_of_one_lt 2 h
  have g := tendsto_nhdsWithin_iff.mpr ⟨t,show ∀ᶠ n : ℕ in atTop, (n:ℝ)^2/b^n ∈ Set.Ioi 0 by
    filter_upwards [eventually_gt_atTop 0] with n hn; exact Set.mem_Ioi.mpr (by positivity)⟩
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp g
-- 80:12-12 ExponentialOverFactorial
theorem exercise_3_2_18_c (b : ℝ) (_ : 1 < b) : Lim (fun n => b^n/n.factorial) 0 :=
  FloorSemiring.tendsto_pow_div_factorial_atTop b
-- 80:12-12 FactorialOverSelfPower
theorem exercise_3_2_18_d : Lim (fun n => n.factorial/(n:ℝ)^n) 0 := tendsto_factorial_div_pow_self_atTop

-- 80:16-18 RootTest
theorem exercise_3_2_19 (p : ∀ n ≥ 1, 0 < u n) (h : Lim (fun n => u n^(1/(n:ℝ))) a)
    (g : a < 1) :
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n in atTop, 0 < u n ∧ u n < r^n) ∧ Lim u 0 := by
  obtain ⟨r,hr,e⟩ := exists_between (max_lt g zero_lt_one)
  obtain ⟨t,s⟩ := max_lt_iff.mp hr
  have k : ∀ᶠ n in atTop, 0 < u n ∧ u n < r^n := by
    filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds t)] with n hn hl
    have y := p n hn
    have z := pow_lt_pow_left₀ hl (by positivity) (show n ≠ 0 by omega)
    rw [one_div,Real.rpow_inv_natCast_pow y.le (by omega)] at z
    exact ⟨y,z⟩
  exact ⟨⟨r,s,e,k⟩,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (example_3_1_11_b s e) (k.mono fun _ d => d.1.le) (k.mono fun _ d => d.2.le)⟩

-- 80:22-22 UnitRootConstant
theorem exercise_3_2_20_a : Lim (fun _ => 1) 1 ∧ Lim (fun n => (1:ℝ)^(1/(n:ℝ))) 1 :=
  ⟨tendsto_const_nhds,example_3_1_11_c one_pos⟩
-- 80:23-24 UnitRootDivergence
theorem exercise_3_2_20_b : p066_l32 (fun n => n) ∧ Lim (fun n => (n:ℝ)^(1/(n:ℝ))) 1 :=
  ⟨example_3_2_8_a,example_3_1_11_d⟩
-- 80:28-29 AsymptoticTransfer
theorem exercise_3_2_21 (h : Lim u a) (g : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, |u n-v n| < ε) :
    Lim v a := by
  have t : Lim (u-v) 0 := by simpa [Lim,Metric.tendsto_nhds,Real.dist_eq,eventually_atTop] using g
  simpa using h.sub t
-- 80:31-32 ExtremalLimits
theorem exercise_3_2_22 (h : Lim u a) (g : Lim v b) :
    Lim (fun n => max (u n) (v n)) (max a b) ∧ Lim (fun n => min (u n) (v n)) (min a b) :=
  ⟨h.max g,h.min g⟩
-- 80:34-35 MiddleLimit
theorem exercise_3_2_23 (h : Lim u a) (g : Lim v b) (t : Lim w c) :
    Lim (fun n => min (min (max (u n) (v n)) (max (v n) (w n))) (max (w n) (u n)))
      (min (min (max a b) (max b c)) (max c a)) :=
  ((h.max g).min (g.max t)).min (t.max h)

abbrev RatioAboveOne := @exercise_3_2_17
abbrev GeometricRatioBelowOne := @exercise_3_2_15_a
abbrev CompareBaseWithTwo := @exercise_3_2_15_b
abbrev IndexOverPowerRatio := @exercise_3_2_15_c
abbrev EightNinthsRatio := @exercise_3_2_15_d
abbrev UnitRatioConstant := @exercise_3_2_16_a
abbrev UnitRatioDivergence := @exercise_3_2_16_b
abbrev SquareTimesPower := @exercise_3_2_18_a
abbrev PowerOverSquare := @exercise_3_2_18_b
abbrev ExponentialOverFactorial := @exercise_3_2_18_c
abbrev FactorialOverSelfPower := @exercise_3_2_18_d
abbrev RootTest := @exercise_3_2_19
abbrev UnitRootConstant := @exercise_3_2_20_a
abbrev UnitRootDivergence := @exercise_3_2_20_b
abbrev AsymptoticTransfer := @exercise_3_2_21
abbrev ExtremalLimits := @exercise_3_2_22
abbrev MiddleLimit := @exercise_3_2_23

end
end Bartle.RealAnalysis.Chapter03
