import Zorich.MathematicalAnalysis1.Chapter05.Oscillation
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Filter Topology
variable {r k m t a b : ℝ}

-- 323:11-19 exercise ConversionFractions | Energy fractions with the thermochemical conversion 4184 J per kilocalorie.
theorem exercise_5_6_1_a :
    (2000:ℝ)^2/(2*1000*4184) = 250/523 ∧ (3000:ℝ)^2/(2*2500*4184) = 225/523 := by norm_num

-- 323:20-23 exercise EnergyFraction | Kinetic-to-input ratio from rest, positive fuel and dry masses.
theorem exercise_5_6_1_b (m r Q α ω : ℝ) (hm : 0 < m) (hr : 0 < r) (hq : 0 < Q)
    (e : ω^2/2 = α*Q) :
    m*(ω*log (1+r/m))^2/(2*r*Q) = α*log (1+r/m)^2/(r/m) := by
  rw [mul_pow]
  generalize log (1+r/m) = l
  field_simp
  linear_combination 2*l^2*e

-- 323:24-25 exercise CitySpeed | At 60 km/h the speed ratio is 1/180; exact dimensionless efficiency.
theorem exercise_5_6_1_c :
    (225:ℝ)/523*((60/3600)/3)^2/(exp ((60/3600)/3)-1) =
    225/523*(1/180)^2/(exp (1/180)-1) := by norm_num

-- PDF 323:26–27. The earlier circular-orbit estimate on printed
-- p. 185 fixes the target speed. Evaluate (5.139) from rest as in
-- part (b), using the liquid-fuel data and no extra velocity losses.
private theorem orbitalExponential :
    14.39191 < exp (8/3) ∧ exp (8/3) < 14.39192 := by
  have cube : exp (8/3) ^ 3 = exp 1 ^ 8 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  have odd : Odd (3 : ℕ) := ⟨1, rfl⟩
  constructor
  · rw [← odd.pow_lt_pow, cube]
    exact lt_trans (by norm_num : (14.39191 : ℝ)^3 < 2.7182818283^8)
      (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide))
  · rw [← odd.pow_lt_pow, cube]
    exact lt_trans (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide : (8 : ℕ) ≠ 0))
      (by norm_num)

theorem exercise_5_6_1_d {v m : ℝ} (speed : 0 ≤ v)
    (orbit : v^2 = 10*(6400*1000)) (mass : 0 < m) :
    let fuel := m * (exp (v/3000) - 1)
    let efficiency := m * v^2 / (2 * fuel * (2500 * 4184))
    0 < fuel ∧ 3000 * log (1 + fuel/m) = v ∧
      efficiency = 1600 / (523 * (exp (8/3) - 1)) ∧
      0.22844 < efficiency ∧ efficiency < 0.22845 := by
  rw [p206_l21 v speed orbit]
  intro fuel efficiency
  have ratio : fuel / m = exp (8/3) - 1 := by
    rw [show fuel = m * (exp (8000/3000) - 1) from rfl, mul_div_cancel_left₀ _ mass.ne']
    norm_num
  obtain ⟨low, high⟩ := orbitalExponential
  have fuelPositive := (div_pos_iff_of_pos_right mass).mp (by rw [ratio]; linarith)
  have terminal : 3000 * log (1 + fuel/m) = 8000 := by
    rw [ratio, add_sub_cancel, log_exp]
    norm_num
  have conversion : (3000 : ℝ)^2 / 2 = 225/523 * (2500 * 4184) := by
    have fraction := exercise_5_6_1_a.2
    rw [div_eq_iff (by norm_num : (2 : ℝ)*2500*4184 ≠ 0)] at fraction
    linarith
  have value : efficiency = 1600 / (523 * (exp (8/3) - 1)) := by
    have formula := exercise_5_6_1_b m fuel _ _ _ mass fuelPositive (by norm_num) conversion
    rw [terminal, ratio, add_sub_cancel, log_exp] at formula
    have nonzero : 0 < exp (8/3) - 1 := by linarith
    exact formula.trans (by field_simp; norm_num)
  have positive : 0 < 523 * (exp (8/3) - 1) := by linarith
  refine ⟨fuelPositive, terminal, value, ?_⟩
  rw [value, lt_div_iff₀ positive, div_lt_iff₀ positive]
  constructor <;> linarith

-- 323:28-29 exercise SpeedStationarity | Necessary scalar equation for an interior optimal positive speed ratio.
theorem exercise_5_6_1_e (h : 0 < t) (p : IsLocalMax (fun x : ℝ => x^2/(exp x-1)) t) :
    2*(1-exp (-t)) = t := by
  have k := p.hasDerivAt_eq_zero ((hasDerivAt_pow 2 t).div ((hasDerivAt_exp t).sub_const 1)
    (sub_ne_zero.mpr (one_lt_exp_iff.mpr h).ne'))
  rw [exp_neg]
  have k := (div_eq_zero_iff.mp k).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (one_lt_exp_iff.mpr h).ne'))
  norm_num at k
  field_simp
  apply (mul_right_cancel₀ h.ne')
  linear_combination k

-- 323:30-31 exercise RatioStationarity | Necessary equation for the optimal fuel-to-body mass ratio.
theorem exercise_5_6_1_f (h : 0 < r) (p : IsLocalMax (fun x : ℝ => log (1+x)^2/x) r) :
    (1+r)*log (1+r) = 2*r := by
  have u := log_pos (by linarith : 1 < 1+r)
  have e := p.hasDerivAt_eq_zero (((((hasDerivAt_id' r).const_add 1).log
    (by positivity)).pow 2).div (hasDerivAt_id' r) h.ne')
  norm_num at e
  field_simp at e
  rcases e with e|e
  · rw [mul_zero] at e
    linarith [(mul_eq_zero.mp e).resolve_left u.ne']
  exact (h.ne' e).elim

private def efficiencySign (x : ℝ) := 2*(1-exp (-x)) - x

private lemma efficiencyBracket : ∃ t ∈ Icc (1.59 : ℝ) 1.60, efficiencySign t = 0 := by
  have lower : 1.8 < exp 0.59 := by
    have estimate := (abs_le.mp (Real.exp_bound (x := 0.59) (by norm_num) (by decide : 0 < 6))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at estimate
    linarith
  have upper : exp 0.60 < 1.83 := by
    have estimate := Real.exp_bound' (x := 0.60) (by norm_num) (by norm_num) (by decide : 0 < 6)
    norm_num [Finset.sum_range_succ, Nat.factorial] at estimate
    linarith
  have left : 0 ≤ efficiencySign 1.59 := by
    have bound : 2.7182818283 * 1.8 < exp 1.59 := by
      rw [show (1.59 : ℝ) = 1 + 0.59 by norm_num, exp_add]
      exact (mul_lt_mul_of_pos_right exp_one_gt_d9 (by norm_num : (0 : ℝ) < 1.8)).trans
        (mul_lt_mul_of_pos_left lower (exp_pos 1))
    unfold efficiencySign
    rw [exp_neg]
    field_simp
    linarith
  have right : efficiencySign 1.60 ≤ 0 := by
    have bound : exp 1.60 < 2.7182818286 * 1.83 := by
      rw [show (1.60 : ℝ) = 1 + 0.60 by norm_num, exp_add]
      exact (mul_lt_mul_of_pos_left upper (exp_pos 1)).trans
        (mul_lt_mul_of_pos_right exp_one_lt_d9 (by norm_num))
    unfold efficiencySign
    rw [exp_neg]
    field_simp
    linarith
  exact intermediate_value_Icc' (by norm_num : (1.59 : ℝ) ≤ 1.60)
    (show ContinuousOn efficiencySign _ by unfold efficiencySign; fun_prop)
    (show (0 : ℝ) ∈ Icc (efficiencySign 1.60) (efficiencySign 1.59) from ⟨right, left⟩)

-- Comparing chords from zero removes the trivial root of the stationary equation.
private lemma efficiencyChord {x y : ℝ} (positive : 0 < x) (order : x < y) :
    x * efficiencySign y < y * efficiencySign x := by
  have yPositive := positive.trans order
  have weight : 0 < x/y := div_pos positive yPositive
  have complement : 0 < 1-x/y := sub_pos.mpr ((div_lt_one yPositive).mpr order)
  have chord := strictConvexOn_exp.2 (mem_univ (-y)) (mem_univ 0)
    (neg_ne_zero.mpr yPositive.ne') weight complement (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero,
    show x/y*(-y) = -x by field_simp, exp_zero] at chord
  field_simp at chord
  unfold efficiencySign
  linarith

private lemma efficiencyMaximum {t : ℝ} (positive : 0 < t) (root : efficiencySign t = 0) :
    ∀ x : ℝ, 0 < x → x ≠ t → x^2/(exp x-1) < t^2/(exp t-1) := by
  let efficiency := fun x : ℝ => x^2/(exp x-1)
  have rate (x : ℝ) (hx : 0 < x) :
      HasDerivAt efficiency (x*exp x*efficiencySign x / (exp x-1)^2) x := by
    have denominator := sub_pos.mpr (one_lt_exp_iff.mpr hx)
    convert! (hasDerivAt_pow 2 x).div ((hasDerivAt_exp x).sub_const 1) denominator.ne' using 1
    unfold efficiencySign
    rw [exp_neg]
    norm_num
    field_simp
  have continuous : ContinuousOn efficiency (Ioi 0) :=
    fun x hx => (rate x hx).continuousAt.continuousWithinAt
  intro x hx different
  rcases different.lt_or_gt with before | after
  · have rising : StrictMonoOn efficiency (Ioc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (continuous.mono (fun _ hy => hy.1))
      intro y hy
      rw [interior_Ioc, mem_Ioo] at hy
      have sign := efficiencyChord hy.1 hy.2
      rw [root, mul_zero] at sign
      rw [(rate y hy.1).deriv]
      exact div_pos (mul_pos (mul_pos hy.1 (exp_pos _)) (pos_of_mul_pos_right sign positive.le))
        (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hy.1)))
    exact rising ⟨hx, before.le⟩ ⟨positive, le_rfl⟩ before
  have falling : StrictAntiOn efficiency (Ici t) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous.mono (fun _ hy => positive.trans_le hy))
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    have yPositive := positive.trans hy
    have sign := efficiencyChord positive hy
    rw [root, mul_zero] at sign
    have negative : efficiencySign y < 0 := by
      by_contra! nonnegative
      exact sign.not_ge (mul_nonneg positive.le nonnegative)
    rw [(rate y yPositive).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos yPositive (exp_pos _))
      negative) (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr yPositive)))
  exact falling (mem_Ici.mpr le_rfl) (mem_Ici.mpr after.le) after

-- 323:28-31 claim OptimalEfficiency | The same positive root gives both the best speed in km/s and the best mass ratio.
theorem p323_l28 :
    ∃ t : ℝ, t ∈ Icc (1.59 : ℝ) 1.60 ∧ 3*t ∈ Icc (4.77 : ℝ) 4.80 ∧
      (∀ x : ℝ, 0 < x → (2*(1-exp (-x)) = x ↔ x = t)) ∧
      (∀ x : ℝ, 0 < x → x ≠ t → x^2/(exp x-1) < t^2/(exp t-1)) ∧
      let r := exp t - 1
      r ∈ Icc (3.87 : ℝ) 4 ∧
      (∀ y : ℝ, 0 < y → ((1+y)*log (1+y) = 2*y ↔ y = r)) ∧
      (∀ y : ℝ, 0 < y → y ≠ r → log (1+y)^2/y < log (1+r)^2/r) := by
  obtain ⟨t, bounds, root⟩ := efficiencyBracket
  have positive : 0 < t := by linarith [bounds.1]
  have unique (x : ℝ) (hx : 0 < x) : 2*(1-exp (-x)) = x ↔ x = t := by
    constructor
    · intro equation
      have otherRoot : efficiencySign x = 0 := sub_eq_zero.mpr equation
      rcases lt_trichotomy x t with before | same | after
      · have sign := efficiencyChord hx before
        rw [otherRoot, root, mul_zero, mul_zero] at sign
        exact (lt_irrefl _ sign).elim
      · exact same
      have sign := efficiencyChord positive after
      rw [otherRoot, root, mul_zero, mul_zero] at sign
      exact (lt_irrefl _ sign).elim
    rintro rfl
    exact sub_eq_zero.mp root
  have maximum := efficiencyMaximum positive root
  refine ⟨t, bounds, ⟨by linarith [bounds.1], by linarith [bounds.2]⟩, unique, maximum, ?_⟩
  intro r
  have conversion : 1+r = exp t := by unfold r; ring
  have balance : (1+r)*t = 2*r := by
    unfold efficiencySign at root
    rw [exp_neg] at root
    field_simp at root
    unfold r
    linarith
  have massPositive : 0 < r := sub_pos.mpr (one_lt_exp_iff.mpr positive)
  have changeVariable (y : ℝ) (hy : 0 < y) : exp (log (1+y)) = 1+y := exp_log (by linarith)
  refine ⟨⟨by nlinarith [bounds.1], by nlinarith [bounds.2]⟩, ?_, ?_⟩
  · intro y hy
    constructor
    · intro equation
      have speed := (unique (log (1+y)) (log_pos (by linarith))).mp (by
        rw [exp_neg, changeVariable y hy]
        field_simp
        linarith)
      rw [← speed, changeVariable y hy] at conversion
      linarith
    intro same
    rw [same, show log (1+r) = t by rw [conversion, log_exp]]
    exact balance
  intro y hy different
  have distinct : log (1+y) ≠ t := by
    intro speed
    rw [← speed, changeVariable y hy] at conversion
    exact different (by linarith)
  have better := maximum (log (1+y)) (log_pos (by linarith)) distinct
  rw [changeVariable y hy, add_sub_cancel_left, ← conversion, add_sub_cancel_left] at better
  rw [show log (1+r) = t by rw [conversion, log_exp]]
  exact better

-- 323:33-35 exercise ThermalPressureCorrection | Differential at the reference temperature, valid through the stated seasonal interval.
theorem exercise_5_6_2_a (H : ℝ) :
    HasDerivAt (fun d => exp (-H*273/(7800*(273+d)))) (exp (-H/7800)*H/(7800*273)) 0 := by
  convert! ((hasDerivAt_const 0 (-H*273)).div (((hasDerivAt_id' (0:ℝ)).const_add 273).const_mul 7800)
    (by norm_num)).exp using 1
  norm_num; ring_nf

-- 323:36-38 exercise TemperatureComparisons | Exact error of the linear correction at each of −40,0,40 (including the zero error).
theorem exercise_5_6_2_b (H : ℝ) (d : ℝ) (hd : d ∈ ({-40,0,40} : Set ℝ)) :
    exp (-H*273/(7800*(273+d)))-exp (-H/7800)*(1+H*d/(7800*273)) =
    exp (-H/7800)*(exp (H*d/(7800*(273+d)))-1-H*d/(7800*273)) := by
  have p : 0 < 273+d := by simp at hd; rcases hd with rfl|rfl|rfl <;> norm_num
  rw [show -H*273/(7800*(273+d)) = -H/7800+H*d/(7800*(273+d)) by field_simp <;> ring,exp_add]
  ring

-- 323:39-44 exercise LinearLapseRate | Pressure factor with positive absolute temperature and nonzero lapse rate; A is gM/R.
theorem exercise_5_6_2_c (T A h : ℝ) (ht : 0 < T) (ha : 0 < a) (p : 0 < T-a*h) :
    let f := fun x => exp ((A/a)*log ((T-a*x)/T))
    f 0 = 1 ∧ HasDerivAt f (-A/(T-a*h)*f h) h := by
  intro f
  refine ⟨by simp [f,ht.ne'],?_⟩
  have d := (((hasDerivAt_id' h).const_mul a).const_sub T).div_const T
  convert! ((d.log (by positivity)).const_mul (A/a)).exp using 1
  unfold f; field_simp <;> ring

-- 323:45-46 exercise MineDepths | Pressure ratios at 1000,3000,9000 m depth, with T=288 K and 0.0065 K/m.
theorem exercise_5_6_2_d (d : ℝ) (hd : d ∈ ({1000,3000,9000} : Set ℝ)) :
    exp (-10/78000*(-d)) = exp (d/7800) ∧
    exp ((273/7800/0.0065)*log ((288-0.0065*(-d))/288)) = (1+13*d/576000)^(70/13:ℝ) := by
  have p : 0 < d := by simp at hd; rcases hd with rfl|rfl|rfl <;> norm_num
  rw [rpow_def_of_pos (by positivity),show (288-0.0065*(-d))/288 = 1+13*d/576000 by ring]
  constructor <;> congr 1 <;> ring

-- 324:4-8 exercise OxygenThreshold | At sea level the model allows survival; isothermal pressure at 3810 m falls short of the threshold.
theorem exercise_5_6_2_e : 0.15 ≤ (1:ℝ)/5 ∧ exp (-3810/7800)/5 < 0.15 := by
  rw [neg_div,exp_neg]
  constructor
  · norm_num
  field_simp; linarith [add_one_le_exp (3810/7800)]

-- 324:10-16 exercise AgeRatio | With mass balance m+r, invert the half-life law. Positive remaining mass is essential.
theorem exercise_5_6_3_a (h : 0 < m) (u : 0 ≤ r) (p : 0 < t) :
    (m+r)*exp (-(log 2/t)*(t*log ((m+r)/m)/log 2)) = m := by
  have k := log_pos (by norm_num : (1:ℝ)<2)
  rw [show -(log 2/t)*(t*log ((m+r)/m)/log 2) = -log ((m+r)/m) by field_simp,
    exp_neg,exp_log (by positivity)]
  field_simp

-- 324:17-19 exercise ImpossibleExtrapolation | Even the shortest requested age exceeds the possible atomic fraction under isolated decay, so replenishment matters.
theorem exercise_5_6_3_b (s : ℝ) (hs : s ∈ ({10^5,10^6,5*10^9} : Set ℝ)) :
    1 < (10:ℝ)⁻¹ ^ 12*exp (s/1600*log 2) := by
  have u : (40:ℝ) < s/1600 := by simp at hs; rcases hs with rfl|rfl|rfl <;> norm_num
  have e := exp_lt_exp.mpr (mul_lt_mul_of_pos_right u (log_pos (by norm_num : (1:ℝ)<2)))
  rw [show exp (40*log 2) = (2:ℝ)^40 by simpa [exp_log (by norm_num : (0:ℝ)<2)] using exp_nat_mul (log 2) 40] at e
  linarith

-- 324:20-39 exercise CombinedLifetime | Independent exponential survival factors give additive rates.
theorem exercise_5_6_3_c (a b t : ℝ) :
    exp (-t/a)*exp (-t/b) = exp (-(a⁻¹+b⁻¹)*t) := by rw [← exp_add]; congr 1; ring

-- 324:40-47 exercise DeficitFraction | Under the single exponential deficit model, the recovered fraction of the stated total input after one time constant.
theorem exercise_5_6_3_d : (201-201*exp (-7/7))/(7*3*67) = (1-(exp 1)⁻¹)/7 := by
  norm_num [exp_neg]; ring

-- 324:48-325:8 exercise InferredLifetime | Solve for the inverse biological rate; units days.
theorem exercise_5_6_3_e :
    (1/9.4-log 2/14.3)⁻¹ ∈ Ioo (17:ℝ) 18 := by
  have l := abs_le.mp log_two_near_10
  obtain ⟨lo,hi⟩ := l
  norm_num at lo hi
  have p : 0 < 1/9.4-log 2/14.3 := by norm_num; linarith
  rw [mem_Ioo,lt_inv_comm₀ (by norm_num) p,inv_lt_comm₀ p (by norm_num)]
  constructor <;> norm_num <;> linarith

-- 325:9-16 open exercise exercise_5_6_4_a | Agreement at thicknesses 1 and 2 alone cannot fix the law at other thicknesses. A continuous multiplicative law for all successive layers suffices.
-- 325:9-16 counterexample LayerMismatch | Normalized positive nonexponential attenuation meeting the single two-layer test.
theorem exercise_5_6_4_a_obstruction :
    ∃ f : ℝ → ℝ, f 0 = 1 ∧ f 2 = f 1*f 1 ∧ (∀ t, 0 < f t) ∧ ¬∃ k, ∀ t, f t = exp (-k*t) := by
  refine ⟨fun t => exp (-(t*(t-1)*(t-2))^2),by norm_num,by norm_num,
    fun t => exp_pos _,?_⟩
  rintro ⟨k,h⟩
  have a := exp_eq_exp.mp (h 1)
  have b := exp_eq_exp.mp (h 3)
  linarith

-- 325:9-16 correction AttenuationLaw | A differentiable multiplicative transmission with unit initial value solves the exponential law.
theorem exercise_5_6_4_a_corrected (f : ℝ → ℝ) (h : ∀ x y, f (x+y) = f x*f y)
    (e : f 0 = 1) (d : HasDerivAt f (-k) 0) (ht : 0 ≤ t) : f t = exp (-k*t) := by
  have q (x : ℝ) : HasDerivAt f (-k*f x) x := by
    have u := (show HasDerivAt f (-k) (x-x) by simpa using d).const_mul (f x)
    have u := u.comp (h := fun t => t-x) x ((hasDerivAt_id' x).sub_const x)
    simpa [Function.comp_def,← h,mul_comm] using u
  simpa [e] using p316_l32 ht (fun x _ => q x)

-- 325:17-22 exercise WaterTransmission | At 1000 cm the four relative transmissions are e⁻¹⁴,e⁻⁰·⁴⁶,e⁻⁰·⁴⁴,e⁻²·⁹.
theorem exercise_5_6_4_b :
    exp (-0.014*1000) < exp (-0.0029*1000) ∧ exp (-0.0029*1000) < exp (-0.00046*1000) ∧
    exp (-0.00046*1000) < exp (-0.00044*1000) := by norm_num [exp_lt_exp]

private lemma shiftedOscillator {x v : ℝ → ℝ} (mass : 0 < m) (spring : 0 < k)
    (motion : p319_l28 m k 0 x v) (start t : ℝ) :
    x t = x start * cos (√(k/m)*(t-start)) + v start / √(k/m) * sin (√(k/m)*(t-start)) := by
  let position := fun u => x (u+start)
  let velocity := fun u => v (u+start)
  have shifted : p319_l28 m k 0 position velocity := by
    intro u
    have shift := (hasDerivAt_id' u).add_const start
    obtain ⟨speed, acceleration⟩ := motion (u+start)
    exact ⟨by simpa [position, velocity, Function.comp_def] using speed.comp u shift,
      by simpa [position, velocity, Function.comp_def] using acceleration.comp u shift⟩
  let frequency := √(k/m)
  let amplitude := v start / frequency
  have same : (position, velocity) =
      (p320_l43 frequency (x start) amplitude, waveRate frequency (x start) amplitude) :=
    (exercise_5_6_5_c mass spring (x start) (v start)).unique
      ⟨shifted, by simp [position], by simp [velocity]⟩ (p320_l70 mass spring _ _)
  simpa [position, frequency, amplitude, p320_l43] using
    congrFun (congrArg Prod.fst same) (t-start)

def angularComponent (x v : Fin 3 → ℝ → ℝ) (i j : Fin 3) (t : ℝ) :=
  x i t * v j t - x j t * v i t

-- 325:42-326:9 exercise SpatialPlane | The conserved vector product gives the plane normal; zero normal requires the scalar solution.
theorem exercise_5_6_6_a (x v : Fin 3 → ℝ → ℝ) (mass : 0 < m) (spring : 0 < k)
    (motion : ∀ i, p319_l28 m k 0 (x i) (v i)) (start t : ℝ) :
    (∀ i j, angularComponent x v i j t = angularComponent x v i j start) ∧
    x 0 t * angularComponent x v 1 2 start + x 1 t * angularComponent x v 2 0 start +
      x 2 t * angularComponent x v 0 1 start = 0 ∧
    ((∀ i j, angularComponent x v i j start = 0) → (∃ i, x i start ≠ 0) →
      ∃ scale : ℝ, ∀ j, x j t = scale * x j start) ∧
    ((∀ i, x i start = 0) → ∃ scale : ℝ, ∀ j, x j t = scale * v j start) := by
  have conserved (i j : Fin 3) : angularComponent x v i j t = angularComponent x v i j start := by
    apply invariant
    intro u
    obtain ⟨speedI, accelerationI⟩ := motion i u
    obtain ⟨speedJ, accelerationJ⟩ := motion j u
    convert! (speedI.mul accelerationJ).sub (speedJ.mul accelerationI) using 1
    ring
  refine ⟨conserved, ?_, ?_, ?_⟩
  · rw [← conserved 1 2, ← conserved 2 0, ← conserved 0 1]
    unfold angularComponent
    ring
  · rintro collinear ⟨i, nonzero⟩
    refine ⟨x i t / x i start, fun j => ?_⟩
    have parallel := collinear i j
    unfold angularComponent at parallel
    rw [div_mul_eq_mul_div, eq_div_iff nonzero, shiftedOscillator mass spring (motion j) start t,
      shiftedOscillator mass spring (motion i) start t]
    linear_combination (sin (√(k/m)*(t-start)) / √(k/m)) * parallel
  · intro atCenter
    refine ⟨sin (√(k/m)*(t-start)) / √(k/m), fun j => ?_⟩
    rw [shiftedOscillator mass spring (motion j) start t, atCenter]
    ring

-- 326:10-11 exercise SpatialEllipse | The full orbit is a linear image of the unit circle, possibly a segment or a point.
theorem exercise_5_6_6_b (x v : Fin 3 → ℝ → ℝ) (mass : 0 < m) (spring : 0 < k)
    (motion : ∀ i, p319_l28 m k 0 (x i) (v i)) (start : ℝ) :
    let frequency := √(k/m)
    let orbit := fun t i => x i t
    let ellipse := fun point : ℝ × ℝ => fun i =>
      x i start * point.1 + v i start / frequency * point.2
    range orbit = ellipse '' {point : ℝ × ℝ | point.1^2 + point.2^2 = 1} ∧
    Function.Periodic orbit (2*π/frequency) ∧
    ((∀ t i, x i t = 0) ∨
      IsLeast {period : ℝ | 0 < period ∧ Function.Periodic orbit period} (2*π/frequency)) := by
  intro frequency orbit ellipse
  have frequencyPositive : 0 < frequency := by unfold frequency; positivity
  have phase (t : ℝ) :
      orbit t = ellipse (cos (frequency*(t-start)), sin (frequency*(t-start))) :=
    funext fun i => shiftedOscillator mass spring (motion i) start t
  have revolution : Function.Periodic orbit (2*π/frequency) := by
    intro t
    rw [phase, phase t, show frequency*(t+2*π/frequency-start) =
      frequency*(t-start)+2*π by field_simp; ring, cos_add_two_pi, sin_add_two_pi]
  refine ⟨?_, revolution, ?_⟩
  · ext point
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(cos (frequency*(t-start)), sin (frequency*(t-start))),
        cos_sq_add_sin_sq (frequency*(t-start)), (phase t).symm⟩
    rintro ⟨⟨a,b⟩, onCircle, rfl⟩
    change a^2+b^2 = 1 at onCircle
    let direction : ℂ := ⟨a,b⟩
    have unit : ‖direction‖ = 1 := by
      have square : ‖direction‖^2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change a*a+b*b = 1
        simpa only [sq] using onCircle
      nlinarith [norm_nonneg direction]
    have horizontal : cos direction.arg = a := by
      simpa only [unit, one_mul] using Complex.norm_mul_cos_arg direction
    have vertical : sin direction.arg = b := by
      simpa only [unit, one_mul] using Complex.norm_mul_sin_arg direction
    refine ⟨start+direction.arg/frequency, ?_⟩
    rw [phase, add_sub_cancel_left, mul_div_cancel₀ _ frequencyPositive.ne', horizontal, vertical]
  by_cases rest : ∀ t i, x i t = 0
  · exact Or.inl rest
  obtain ⟨t, moving⟩ := not_forall.mp rest
  obtain ⟨i, displaced⟩ := not_forall.mp moving
  refine Or.inr ⟨⟨by positivity, revolution⟩, ?_⟩
  rintro period ⟨positive, repeats⟩
  -- Opposite time shifts cancel the velocity term, even for a degenerate ellipse.
  have forward := shiftedOscillator mass spring (motion i) t (t+period)
  have backward := shiftedOscillator mass spring (motion i) t (t-period)
  change Function.Periodic orbit period at repeats
  rw [show x i (t+period) = x i t from congrFun (repeats t) i, add_sub_cancel_left] at forward
  rw [show x i (t-period) = x i t from congrFun (repeats.sub_eq t) i,
    show t-period-t = -period by ring, mul_neg, cos_neg, sin_neg] at backward
  have fullTurn : cos (frequency*period) = 1 := by
    apply mul_left_cancel₀ displaced
    unfold frequency
    linarith only [forward, backward]
  by_contra! shorter
  have shortPhase : frequency*period < 2*π := by
    rw [mul_comm]
    exact (lt_div_iff₀ frequencyPositive).mp shorter
  have positivePhase := mul_pos frequencyPositive positive
  exact positivePhase.ne' ((cos_eq_one_iff_of_lt_of_lt
    ((neg_lt_zero.mpr two_pi_pos).trans positivePhase) shortPhase).mp fullTurn)

-- 326:12-12 exercise SpatialEnergy | Sum the scalar conservation laws across spatial coordinates.
theorem exercise_5_6_6_c (x v : Fin 3 → ℝ → ℝ) (hm : 0 < m)
    (h : ∀ i, p319_l28 m k 0 (x i) (v i)) (s t : ℝ) :
    ∑ i, (m*v i t^2+k*x i t^2) = ∑ i, (m*v i s^2+k*x i s^2) := by
  apply Finset.sum_congr rfl
  intro i _
  have e := exercise_5_6_5_a_corrected hm (h i) t s
  unfold energy at e; linarith

-- 326:13-14 exercise SpatialUniqueness | At a shifted time origin the IVP is unique coordinate by coordinate.
theorem exercise_5_6_6_d (hm : 0 < m) (hk : 0 < k) (X V : Fin 3 → ℝ) :
    ∃! s : Fin 3 → (ℝ → ℝ) × (ℝ → ℝ),
      ∀ i, p319_l28 m k 0 (s i).1 (s i).2 ∧ (s i).1 0 = X i ∧ (s i).2 0 = V i := by
  choose s h u using fun i => show ∃ s : (ℝ → ℝ) × (ℝ → ℝ),
      (p319_l28 m k 0 s.1 s.2 ∧ s.1 0 = X i ∧ s.2 0 = V i) ∧
      ∀ r : (ℝ → ℝ) × (ℝ → ℝ), p319_l28 m k 0 r.1 r.2 ∧ r.1 0 = X i ∧ r.2 0 = V i → r = s
    from exercise_5_6_5_c hm hk (X i) (V i)
  exact ⟨s,h,fun v e => funext fun i => u i _ (e i)⟩

-- 326:15-26 exercise ComplexHarmonicModes | Shift the time origin to the initial time; exponential coefficients give the linear image of the circle.
theorem exercise_5_6_7_a (z v : ℂ) (t : ℝ) :
    (z-Complex.I*v)/2*Complex.exp (t*Complex.I)+(z+Complex.I*v)/2*Complex.exp (-(t:ℂ)*Complex.I)
      = z*Complex.cos t+v*Complex.sin t := by
  rw [Complex.exp_mul_I,(p293_l35 _).2.2]
  linear_combination -v*Complex.sin t*Complex.I_sq

def harmonicPoint (z v : ℂ) (t : ℝ) := z * ↑(cos t) + v * ↑(sin t)

private lemma quarterTurnOrbit (z : ℂ) :
    range (harmonicPoint z (z*Complex.I)) = {w : ℂ | ‖w‖ = ‖z‖} := by
  have rotation (t : ℝ) :
      harmonicPoint z (z*Complex.I) t = z * Complex.exp (t*Complex.I) := by
    rw [harmonicPoint, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change ‖harmonicPoint z (z*Complex.I) t‖ = ‖z‖
    rw [rotation, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  intro onCircle
  change ‖w‖ = ‖z‖ at onCircle
  by_cases center : z = 0
  · have zero : w = 0 := norm_eq_zero.mp (by rw [onCircle, center, norm_zero])
    exact ⟨0, by rw [rotation, center, zero, zero_mul]⟩
  obtain ⟨angle, polar⟩ := (Complex.norm_eq_one_iff (w/z)).mp (by
    rw [norm_div, onCircle, div_self (norm_ne_zero_iff.mpr center)])
  exact ⟨angle, by rw [rotation, polar, mul_div_cancel₀ _ center]⟩

-- 326:24-26 claim HarmonicOrbitShapes | Include the zero-radius circle and the collapsed segment when both initial vectors vanish.
theorem p326_l24 (z v : ℂ) :
    (range (harmonicPoint z v) = {w : ℂ | ‖w‖ = ‖z‖} ↔
      ‖v‖ = ‖z‖ ∧ v.re*z.re + v.im*z.im = 0) ∧
    ((∃ endpoint : ℂ, range (harmonicPoint z v) =
      (fun s : ℝ => endpoint * ↑s) '' Icc (-1) 1) ↔
      ∃ (axis : ℂ) (a b : ℝ), z = axis * ↑a ∧ v = axis * ↑b) := by
  have initial : harmonicPoint z v 0 = z := by simp [harmonicPoint]
  have quarter : harmonicPoint z v (π/2) = v := by simp [harmonicPoint]
  constructor
  · constructor
    · intro circle
      have radius (t : ℝ) : ‖harmonicPoint z v t‖ = ‖z‖ := by
        change harmonicPoint z v t ∈ {w : ℂ | ‖w‖ = ‖z‖}
        rw [← circle]
        exact mem_range_self t
      have equalLength : ‖v‖ = ‖z‖ := by rw [← quarter, radius]
      refine ⟨equalLength, ?_⟩
      have diagonal := congrArg (fun r : ℝ => r^2) (radius (π/4))
      have midpoint : harmonicPoint z v (π/4) = (z+v) * ↑(√2/2 : ℝ) := by
        rw [harmonicPoint, cos_pi_div_four, sin_pi_div_four, add_mul]
      have equalSquares := congrArg (fun r : ℝ => r^2) equalLength
      rw [midpoint, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at diagonal
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at diagonal equalSquares
      linarith only [diagonal, equalSquares]
    rintro ⟨equalLength, orthogonal⟩
    by_cases center : z = 0
    · have zero : v = 0 := norm_eq_zero.mp (by rw [equalLength, center, norm_zero])
      simpa [center, zero] using quarterTurnOrbit z
    have unit : ‖v/z‖ = 1 := by rw [norm_div, equalLength, div_self (norm_ne_zero_iff.mpr center)]
    have imaginary : (v/z).re = 0 := by
      rw [Complex.div_re, ← add_div, orthogonal, zero_div]
    have sign : (v/z).im = 1 ∨ (v/z).im = -1 := by
      have square := Complex.normSq_eq_norm_sq (v/z)
      rw [Complex.normSq_apply, imaginary, unit] at square
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (v/z).im^2 = (1:ℝ)^2)
    rcases sign with positive | negative
    · have direction : v/z = Complex.I := Complex.ext imaginary positive
      rw [(div_eq_iff center).mp direction, mul_comm Complex.I, quarterTurnOrbit]
    have direction : v/z = -Complex.I := by
      apply Complex.ext <;> simp [imaginary, negative]
    have reversed (t : ℝ) : harmonicPoint z v t = harmonicPoint z (z*Complex.I) (-t) := by
      unfold harmonicPoint
      rw [(div_eq_iff center).mp direction, cos_neg, sin_neg, Complex.ofReal_neg]
      ring
    rw [← quarterTurnOrbit z]
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, (reversed t).symm⟩
    rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [reversed, neg_neg]⟩
  constructor
  · rintro ⟨endpoint, segment⟩
    have onSegment (t : ℝ) : harmonicPoint z v t ∈ (fun s : ℝ => endpoint * ↑s) '' Icc (-1) 1 := by
      rw [← segment]
      exact mem_range_self t
    obtain ⟨a, _, first⟩ := onSegment 0
    obtain ⟨b, _, second⟩ := onSegment (π/2)
    exact ⟨endpoint, a, b, initial.symm.trans first.symm, quarter.symm.trans second.symm⟩
  rintro ⟨axis, a, b, rfl, rfl⟩
  let phase : ℂ := ⟨b,a⟩
  let endpoint := axis * ↑‖phase‖
  have along (t : ℝ) : harmonicPoint (axis * ↑a) (axis * ↑b) t =
      endpoint * ↑(sin (t+phase.arg)) := by
    have amplitude : a*cos t+b*sin t = ‖phase‖*sin (t+phase.arg) := by
      simpa only [p320_l43, one_mul, phase] using p321_l04_corrected 1 a b t
    unfold harmonicPoint endpoint
    rw [mul_assoc axis (↑‖phase‖ : ℂ), ← Complex.ofReal_mul, ← amplitude]
    push_cast
    ring
  refine ⟨endpoint, ?_⟩
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨sin (t+phase.arg), ⟨neg_one_le_sin _, sin_le_one _⟩, (along t).symm⟩
  rintro ⟨s, bounds, rfl⟩
  exact ⟨arcsin s - phase.arg, by rw [along, sub_add_cancel, sin_arcsin bounds.1 bounds.2]⟩

private lemma complexRadiusSquare (z : ℂ) : (↑(‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma squaredOrbitRate {z v : ℝ → ℂ} {inverse : ℝ → ℝ} {s : ℝ}
    (speed : HasDerivAt z (v t) t) (regular : z t ≠ 0)
    (clockRate : HasDerivAt inverse (‖z t‖^2)⁻¹ s) (atTime : inverse s = t) :
    HasDerivAt (fun u => (z (inverse u))^2) (2 * (v t / star (z t))) s := by
  have conjugate := star_ne_zero.mpr regular
  have simplifyRate : (‖z t‖^2 : ℝ)⁻¹ • (v t * z t + z t * v t) = 2 * (v t / star (z t)) := by
    rw [Complex.real_smul, Complex.ofReal_inv, complexRadiusSquare]
    field_simp
    ring
  have product := (speed.mul speed).scomp_of_eq s clockRate atTime.symm
  rw [simplifyRate] at product
  simpa only [Function.comp_def, Pi.mul_apply, sq] using product

private lemma squaredOrbitAcceleration (z v : ℂ) (regular : z ≠ 0) :
    (‖z‖^2 : ℝ)⁻¹ • (2 * ((-z * star z - v * star v) / (star z)^2)) =
      (-(2 * (‖v‖^2 + ‖z‖^2)) / ‖z^2‖^3 : ℝ) • z^2 := by
  have conjugate := star_ne_zero.mpr regular
  rw [norm_pow, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow (‖z‖^2) 3, complexRadiusSquare, complexRadiusSquare, Complex.ofReal_ofNat]
  field_simp
  ring

-- 326:27-35 exercise SquaredOrbitForce | Squaring the orbit and changing the clock gives an inverse-square acceleration off collisions.
theorem exercise_5_6_7_b (z v : ℝ → ℂ) (clock : ℝ → ℝ)
    (speed : ∀ u, HasDerivAt z (v u) u) (acceleration : ∀ u, HasDerivAt v (-z u) u)
    (rate : ∀ u, HasDerivAt clock (‖z u‖^2) u) (t : ℝ) (regular : z t ≠ 0) :
    let conserved := ‖v 0‖^2 + ‖z 0‖^2
    (∀ u, ‖v u‖^2 + ‖z u‖^2 = conserved) ∧
    ∃ inverse : ℝ → ℝ, (∀ᶠ u in 𝓝 t, inverse (clock u) = u) ∧
      (∀ᶠ s in 𝓝 (clock t), clock (inverse s) = s) ∧
      let orbit := fun s => (z (inverse s))^2
      HasDerivAt orbit (2 * (v t / star (z t))) (clock t) ∧
      HasDerivAt (deriv orbit) ((-(2*conserved) / ‖orbit (clock t)‖^3) • orbit (clock t))
        (clock t) := by
  intro conserved
  have constantEnergy (u : ℝ) : ‖v u‖^2 + ‖z u‖^2 = conserved := by
    refine invariant (fun r => ‖v r‖^2 + ‖z r‖^2) ?_ u 0
    intro r
    convert! (acceleration r).norm_sq.add (speed r).norm_sq using 1
    rw [inner_neg_right, real_inner_comm (z r) (v r)]
    ring
  have strict (u : ℝ) : HasStrictDerivAt clock (‖z u‖^2) u :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun r => ‖z r‖^2)
      (Eventually.of_forall rate) ((speed u).continuousAt.norm.pow 2)
  have nonzero := pow_ne_zero 2 (norm_ne_zero_iff.mpr regular)
  let inverse := (strict t).localInverse clock _ t nonzero
  have left : ∀ᶠ u in 𝓝 t, inverse (clock u) = u := (strict t).eventually_left_inverse nonzero
  refine ⟨constantEnergy, inverse, left, (strict t).eventually_right_inverse nonzero, ?_⟩
  intro orbit
  have clockRate : HasDerivAt inverse (‖z t‖^2)⁻¹ (clock t) :=
    ((strict t).to_localInverse nonzero).hasDerivAt
  refine ⟨squaredOrbitRate (speed t) regular clockRate left.self_of_nhds, ?_⟩
  -- Identify the first derivative on a neighborhood before differentiating again.
  let transformedVelocity := fun u => 2 * (v u / star (z u))
  have nearbyRate : deriv orbit =ᶠ[𝓝 (clock t)] transformedVelocity ∘ inverse := by
    change ∀ᶠ s in 𝓝 (clock t), deriv orbit s = (transformedVelocity ∘ inverse) s
    rw [← (strict t).map_nhds_eq nonzero, eventually_map]
    filter_upwards [left.eventually_nhds, (speed t).continuousAt.eventually_ne regular] with u localLeft away
    have localRate := ((strict u).to_local_left_inverse
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr away)) localLeft).hasDerivAt
    rw [Function.comp_apply, localLeft.self_of_nhds]
    exact (squaredOrbitRate (speed u) away localRate localLeft.self_of_nhds).deriv
  have velocityRate := ((acceleration t).fun_div (speed t).star (star_ne_zero.mpr regular)).const_mul 2
  have second := velocityRate.scomp_of_eq (clock t) clockRate left.self_of_nhds.symm
  rw [squaredOrbitAcceleration (z t) (v t) regular, constantEnergy] at second
  have current : orbit (clock t) = z t ^ 2 := by unfold orbit; rw [left.self_of_nhds]
  rw [current]
  exact second.congr_of_eventuallyEq nearbyRate

-- 326:36-37 open exercise exercise_5_6_7_c | The focal identity applies to bounded noncollision orbits arising by squaring. Unrestricted inverse-square motion can be unbound; justify the converse only in the elliptic regime.
-- 326:38-48 exercise EulerOrbit | Explicit simultaneous Euler step: initial unit circle data drift outward already at the first step.
theorem exercise_5_6_7_d (h : ℝ) (p : 0 < h) :
    let step := fun z v : ℂ => (z+v*h,v-z*h/↑(‖z‖^3))
    (step 1 Complex.I).2 = Complex.I-h ∧ 1 < ‖(step 1 Complex.I).1‖ := by
  dsimp
  refine ⟨by simp,?_⟩
  have e : 1 < ‖1+Complex.I*h‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp; nlinarith
  nlinarith [norm_nonneg (1+Complex.I*h)]

abbrev ConversionFractions := @exercise_5_6_1_a
abbrev EnergyFraction := @exercise_5_6_1_b
abbrev CitySpeed := @exercise_5_6_1_c
abbrev SatelliteEfficiency := @exercise_5_6_1_d
abbrev SpeedStationarity := @exercise_5_6_1_e
abbrev RatioStationarity := @exercise_5_6_1_f
abbrev OptimalEfficiency := @p323_l28
abbrev ThermalPressureCorrection := @exercise_5_6_2_a
abbrev TemperatureComparisons := @exercise_5_6_2_b
abbrev LinearLapseRate := @exercise_5_6_2_c
abbrev MineDepths := @exercise_5_6_2_d
abbrev OxygenThreshold := @exercise_5_6_2_e
abbrev AgeRatio := @exercise_5_6_3_a
abbrev ImpossibleExtrapolation := @exercise_5_6_3_b
abbrev CombinedLifetime := @exercise_5_6_3_c
abbrev DeficitFraction := @exercise_5_6_3_d
abbrev InferredLifetime := @exercise_5_6_3_e
abbrev LayerMismatch := @exercise_5_6_4_a_obstruction
abbrev AttenuationLaw := @exercise_5_6_4_a_corrected
abbrev WaterTransmission := @exercise_5_6_4_b
abbrev SpatialPlane := @exercise_5_6_6_a
abbrev SpatialEllipse := @exercise_5_6_6_b
abbrev SpatialEnergy := @exercise_5_6_6_c
abbrev SpatialUniqueness := @exercise_5_6_6_d
abbrev ComplexHarmonicModes := @exercise_5_6_7_a
abbrev HarmonicOrbitShapes := @p326_l24
abbrev SquaredOrbitForce := @exercise_5_6_7_b
abbrev EulerOrbit := @exercise_5_6_7_d

end
end Zorich.MathematicalAnalysis1.Chapter05
