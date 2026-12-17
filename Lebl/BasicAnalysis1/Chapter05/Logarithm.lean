import Lebl.BasicAnalysis1.Chapter05.Primitives
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Set Filter
open scoped Topology
variable {a b c x y : ℝ}

theorem p207_l12 (x : ℝ) (n : ℕ) :
    x^n = ∏ _i ∈ Finset.range n, x ∧ x^0 = 1 ∧
    (x ≠ 0 → x ^ (-(n:ℤ)) = 1/x^n) := by
  simp [zpow_neg,one_div]
abbrev NaturalAndNegativePowers := p207_l12

theorem p207_l16 (h : 0 < x) (n : ℤ) {m : ℕ} (hm : m ≠ 0) :
    (∃! z : ℝ, 0 < z ∧ z ^ m = x) ∧
    x ^ ((n:ℝ) / m) = (x ^ ((m:ℝ)⁻¹)) ^ n := by
  constructor
  · refine ⟨_,⟨rpow_pos_of_pos h _,rpow_inv_natCast_pow h.le hm⟩,?_⟩
    rintro z ⟨i,rfl⟩
    exact (pow_rpow_inv_natCast i.le hm).symm
  rw [div_eq_mul_inv,mul_comm,rpow_mul_intCast h.le]
abbrev PositiveRootAndRationalPower := @p207_l16

theorem p207_l20 (h : 0 < x) (n k : ℤ) {m l : ℕ} (u : m ≠ 0) (v : l ≠ 0)
    (e : (n:ℝ)/m = (k:ℝ)/l) : (x ^ ((m:ℝ)⁻¹)) ^ n = (x ^ ((l:ℝ)⁻¹)) ^ k := by
  rw [← (p207_l16 h n u).2,e,(p207_l16 h k v).2]
abbrev RationalPowerIndependentOfFraction := @p207_l20

theorem positivePrimitive {F : ℝ → ℝ} (h : 0 < a) (k : 0 < b)
    (t : ∀ x : ℝ, 0 < x → HasDerivAt F (1/x) x) :
    area (fun x => 1/x) a b = F b-F a := by
  have u {r s : ℝ} (i : 0 < r) (j : r ≤ s) :
      area (fun x => 1/x) r s = F s-F r := by
    apply primitive j
    · exact continuousOn_const.div continuousOn_id fun x hx => (i.trans_le hx.1).ne'
    exact fun _ hx => t _ (i.trans_le hx.1)
  rcases le_total a b with e|e
  · exact u h e
  rw [(p188_l49 _ _ _).1,u k e,neg_sub]

theorem p207_l44 (h : 0 < a) (k : 0 < b) :
    area (fun x => 1/x) a b = log b-log a :=
  positivePrimitive h k fun x hx => by simpa using hasDerivAt_log hx.ne'
abbrev ReciprocalIntegral := @p207_l44

theorem p203_l28 (h : 0 < x) : log x = area (fun t => 1/t) 1 x := by
  rw [p207_l44 zero_lt_one h,log_one,sub_zero]
abbrev LogAsNormalizedArea := @p203_l28

theorem p207_l55 (h : 0 < x) (k : 0 < y) :
    area (fun t => 1/t) 1 x = area (fun t => 1/t) y (x*y) := by
  rw [p207_l44 zero_lt_one h,p207_l44 k (mul_pos h k),log_one,log_mul h.ne' k.ne']
  ring
abbrev MultiplicativeShiftOfReciprocal := @p207_l55

theorem p208_l43 (L : ℝ → ℝ) (i : L 1 = 0)
    (t : ∀ x : ℝ, 0 < x → HasDerivAt L (1/x) x) :
    EqOn L log (Ioi 0) := by
  intro x hx
  simpa [i] using (positivePrimitive zero_lt_one hx t).symm.trans (p207_l44 zero_lt_one hx)
abbrev UniquenessOfNormalizedLog := p208_l43

theorem proposition_5_4_1 :
    log 1 = 0 ∧ (∀ x : ℝ, 0 < x → HasDerivAt log (1/x) x) ∧
    StrictMonoOn log (Ioi 0) ∧ BijOn log (Ioi 0) univ ∧
    Tendsto log (𝓝[>] 0) atBot ∧ Tendsto log atTop atTop ∧
    (∀ x y : ℝ, 0 < x → 0 < y → log (x*y) = log x+log y) ∧
    (∀ x : ℝ, 0 < x → ∀ q : ℚ, log (x^(q:ℝ)) = q*log x) ∧
    (∀ L : ℝ → ℝ, L 1 = 0 → (∀ x : ℝ, 0 < x → HasDerivAt L (1/x) x) → EqOn L log (Ioi 0)) :=
  ⟨log_one,fun _ hx => by simpa using hasDerivAt_log hx.ne',strictMonoOn_log,
    ⟨fun _ _ => mem_univ _,strictMonoOn_log.injOn,fun t _ => ⟨exp t,exp_pos _,log_exp t⟩⟩,
    tendsto_log_nhdsGT_zero,tendsto_log_atTop,fun _ _ h k => log_mul h.ne' k.ne',
    fun _ h _ => log_rpow h _,p208_l43⟩
abbrev LogarithmCharacterization := proposition_5_4_1

theorem p208_l06 :
    1/2 ≤ log 2 ∧ ∀ y : ℝ, ∃ n : ℕ, y < log (2^n) := by
  have l : 1/2 ≤ log 2 := by
    have u := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at u; linarith
  refine ⟨l,fun y => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*y)
  refine ⟨n,?_⟩
  rw [log_pow]; nlinarith [show (0:ℝ) ≤ n by positivity]
abbrev DyadicLogCofinality := p208_l06

theorem p208_l25 (h : 0 < x) : log x = -log (1/x) := by simp
abbrev ReciprocalLog := @p208_l25
abbrev p208_l55 := Real.log
abbrev NaturalLogarithm := p208_l55

theorem p209_l16 : area (fun x => 1/x) 1 4 = log 4 := by
  simp [p207_l44 zero_lt_one (by norm_num : (0:ℝ) < 4)]
abbrev LogFourArea := p209_l16

theorem p210_l48 (E : ℝ → ℝ) (i : E 0 = 1) (t : ∀ x, HasDerivAt E (E x) x) :
    E = exp := by
  funext x
  have d (z : ℝ) : HasDerivAt (fun y => E y * exp (-y)) 0 z := by
    convert (t z).mul (hasDerivAt_id' z).neg.exp using 1
    ring
  have u := everywhere continuous_const d 0 x
  have z : area (fun _ => (0:ℝ)) 0 x = 0 := by
    rcases le_total 0 x with e|e
    · simpa using (example_5_1_11 e 0).2
    rw [(p188_l49 _ _ _).1,(example_5_1_11 e 0).2]; ring
  rw [z,i,neg_zero,exp_zero,one_mul,exp_neg,← div_eq_mul_inv] at u
  exact (div_eq_one_iff_eq (exp_ne_zero x)).mp (by linarith)
abbrev RealValuedExponentialUniqueness := p210_l48

theorem proposition_5_4_2 :
    exp 0 = 1 ∧ (∀ x, HasDerivAt exp (exp x) x) ∧ StrictMono exp ∧
    BijOn exp univ (Ioi 0) ∧ Tendsto exp atBot (𝓝 0) ∧ Tendsto exp atTop atTop ∧
    (∀ x y, exp (x+y) = exp x*exp y) ∧
    (∀ (q : ℚ) (x : ℝ), exp (q*x) = exp x ^ (q:ℝ)) ∧
    (∀ E : ℝ → ℝ, E 0 = 1 → (∀ x, HasDerivAt E (E x) x) → E = exp) :=
  ⟨exp_zero,hasDerivAt_exp,exp_strictMono,
    ⟨fun x _ => exp_pos x,exp_strictMono.injective.injOn,fun y h => ⟨log y,mem_univ _,exp_log h⟩⟩,
    tendsto_exp_atBot,tendsto_exp_atTop,exp_add,fun q x => by rw [mul_comm,exp_mul],p210_l48⟩
abbrev ExponentialCharacterization := proposition_5_4_2

theorem p209_l32 : (∀ x : ℝ, 0 < x → exp (log x) = x) ∧ ∀ x, log (exp x) = x :=
  ⟨fun _ => exp_log,log_exp⟩
abbrev MutualInverses := p209_l32
abbrev p210_l35 := Real.exp
abbrev Exponential := p210_l35

theorem p211_l07 (h : 0 < x) (y : ℝ) : x ^ y = exp (y*log x) := by
  rw [rpow_def_of_pos h,mul_comm]
abbrev RealExponentiation := @p211_l07

theorem p211_l11_continuity (h : 0 < x) : Continuous (fun t : ℝ => x^t) := by
  simp_rw [p211_l07 h]
  exact (continuous_id.mul continuous_const).exp
abbrev ContinuousExponentParameter := @p211_l11_continuity

theorem p211_l11 (h : 0 < x) {q : ℕ → ℚ} (t : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => x ^ (q n:ℝ)) atTop (𝓝 (x^y)) := by
  exact (p211_l11_continuity h).continuousAt.tendsto.comp t
abbrev RationalApproximationOfExponent := @p211_l11

def p211_l15 := exp 1
abbrev EulerNumber := p211_l15
theorem p211_l17 (x : ℝ) : EulerNumber ^ x = exp x := exp_one_rpow x
abbrev EulerBase := p211_l17

theorem proposition_5_4_3 (x y : ℝ) :
    exp (x*y) = exp x ^ y ∧ (0 < x → log (x^y) = y*log x) :=
  ⟨exp_mul x y,fun h => log_rpow h y⟩
abbrev ExponentRules := proposition_5_4_3

theorem remark_5_4_5 :
    (∀ L : ℝ → ℝ, L 1 = 0 → (∀ x : ℝ, 0 < x → HasDerivAt L (1/x) x) → EqOn L log (Ioi 0)) ∧
    (∀ E : ℝ → ℝ, E 0 = 1 → (∀ x, HasDerivAt E (E x) x) → E = exp) :=
  ⟨p208_l43,p210_l48⟩
abbrev InitialConditionsSuffice := remark_5_4_5

theorem exercise_5_4_1 (h : 0 < x) (k : 0 < b) (y z : ℝ) :
    HasDerivAt (fun t : ℝ => t^y) (y*x^(y-1)) x ∧
    HasDerivAt (fun t : ℝ => b^t) (log b * b^z) z :=
  ⟨hasDerivAt_rpow_const (.inl h.ne'),by simpa using (hasDerivAt_id' z).const_rpow k⟩
abbrev PowerAndBaseDerivatives := @exercise_5_4_1

abbrev p211_l40 := Real.logb
abbrev BaseLogarithm := p211_l40

theorem exercise_5_4_2_a (h : 0 < b) (n : b ≠ 1) (k : 0 < y) :
    ∃! x : ℝ, y = b^x := by
  refine ⟨logb b y,(rpow_logb h n k).symm,fun z i => ?_⟩
  rw [i,logb_rpow h n]
abbrev BaseExponentUnique := @exercise_5_4_2_a
theorem exercise_5_4_2_b (h : 0 < b) (n : b ≠ 1) (k : 0 < x) :
    logb b x = log x/log b := rfl
abbrev BaseLogRatio := @exercise_5_4_2_b
theorem exercise_5_4_2_c (h : 0 < b) (n : b ≠ 1) (k : 0 < x) (l : 0 < c) (m : c ≠ 1) :
    logb b x = logb c x / logb c b := by
  unfold logb
  field_simp [log_ne_zero_of_pos_of_ne_one h n,log_ne_zero_of_pos_of_ne_one l m]
abbrev ChangeOfBase := @exercise_5_4_2_c
theorem exercise_5_4_2_d (h : 0 < b) (n : b ≠ 1) (i : 0 < x) :
    (∀ y : ℝ, 0 < y → logb b (x*y) = logb b x + logb b y) ∧
    ∀ y : ℝ, logb b (x^y) = y*logb b x :=
  ⟨fun _ j => logb_mul i.ne' j.ne',fun _ => logb_rpow_eq_mul_logb_of_pos i⟩
abbrev BaseLogLaws := @exercise_5_4_2_d

theorem p212_l44 (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*log (1+x/n)) atTop (𝓝 x) := by
  by_cases h : x = 0
  · subst x; simp
  have u : Tendsto (fun n : ℕ => x/n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat x,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n i
    exact div_ne_zero h (by positivity)
  have d := ((hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp u).const_mul x
  simp only [Function.comp_def,smul_eq_mul,log_one,sub_zero,inv_one,mul_one] at d
  apply d.congr'
  filter_upwards with n
  rw [inv_div,← mul_assoc,mul_div_cancel₀ _ h]
abbrev LogarithmOfCompounding := p212_l44

theorem exercise_5_4_5 (x : ℝ) :
    Tendsto (fun n : ℕ => (1+x/n)^n) atTop (𝓝 (exp x)) := by
  apply (p212_l44 x).exp.congr'
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat x).eventually
    (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with n i
  have p : 0 < 1+x/n := by linarith
  rw [← log_pow,exp_log (pow_pos p n)]
abbrev ContinuousCompounding := exercise_5_4_5

theorem exercise_5_4_6_a {n : ℕ} (h : 2 ≤ n) :
    (harmonic n:ℝ)-1 ≤ log n ∧ log n ≤ (harmonic (n-1):ℝ) := by
  constructor
  · linarith [harmonic_le_one_add_log n]
  simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using log_add_one_le_harmonic (n-1)
abbrev HarmonicLogSandwich := @exercise_5_4_6_a
theorem exercise_5_4_6_b :
    Tendsto (fun n : ℕ => (harmonic n:ℝ)-log n) atTop (𝓝 eulerMascheroniConstant) :=
  tendsto_harmonic_sub_log
abbrev EulerMascheroniLimit := exercise_5_4_6_b

theorem exercise_5_4_7 : Tendsto (fun x => log x/x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
abbrev LogSublinear := exercise_5_4_7

theorem exercise_5_4_8_counterexample :
    ¬ exp 0 ≤ exp 0*((0-0)/(0-0)) + exp 0*((0-0)/(0-0)) := by norm_num
abbrev CollapsedChordFails := exercise_5_4_8_counterexample
theorem exercise_5_4_8_corrected (h : a < b) (t : x ∈ Icc a b) :
    exp x ≤ exp a*((b-x)/(b-a)) + exp b*((x-a)/(b-a)) := by
  have p := sub_pos.mpr h
  have k := convexOn_exp.2 (mem_univ a) (mem_univ b)
    (div_nonneg (sub_nonneg.mpr t.2) p.le) (div_nonneg (sub_nonneg.mpr t.1) p.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at k
  rw [show (b-x)/(b-a)*a+(x-a)/(b-a)*b = x by field_simp; ring] at k
  simpa only [mul_comm] using k
abbrev ExponentialSecantBound := @exercise_5_4_8_corrected

theorem exercise_5_4_9 :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 1) := by
  have t := (exercise_5_4_7.comp tendsto_natCast_atTop_atTop).exp
  rw [exp_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [p211_l07 (by exact_mod_cast hn : (0:ℝ) < n)]
  simp [Function.comp,div_eq_mul_inv,mul_comm]
abbrev NthRootViaLog := exercise_5_4_9

end Lebl.BasicAnalysis1.Chapter05
