import Zoerich.MathematicalAnalysis1.Chapter03.LimitLaws
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Zoerich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real
variable {a x y b : ℝ} {m n : ℕ}

-- 138:36-41 claim NaturalExponents | Recursive powers and cancellation of a smaller exponent.
theorem example_3_2_10_a1 (h : 1 < a) (p : n < m) :
    a^1 = a ∧ a^(n+1) = a^n*a ∧ a^m/a^n = a^(m-n) := by
  have k : 0 < a := by linarith
  exact ⟨pow_one _,pow_succ _ _,(div_eq_iff (by positivity : a^n ≠ 0)).mpr
    (by rw [← pow_add,Nat.sub_add_cancel p.le])⟩

-- 138:42-139:6 claim IntegerExponents | Extend by the unit and inverse; addition remains multiplication.
theorem example_3_2_10_a2 (h : 0 < a) (i j : ℤ) :
    a^(0:ℤ) = 1 ∧ a^(-i) = 1/a^i ∧ a^i*a^j = a^(i+j) := by
  simp [one_div,zpow_neg,zpow_add₀ h.ne']

-- 139:7-16 claim RationalRoot | The positive root is unique and integer powers of it give the rational exponent.
theorem example_3_2_10_a3 (h : 0 < a) (p : n ≠ 0) (i : ℤ) :
    (∃! t : ℝ, 0 < t ∧ t^n = a) ∧ a^((i:ℝ)/n) = (a^(1/(n:ℝ)))^i := by
  refine ⟨⟨a^((n:ℝ)⁻¹),⟨by positivity,rpow_inv_natCast_pow h.le p⟩,?_⟩,?_⟩
  · rintro t ⟨u,rfl⟩
    rw [← Real.rpow_natCast_mul u.le, mul_inv_cancel₀ (by exact_mod_cast p),Real.rpow_one]
  rw [← Real.rpow_mul_intCast h.le,show (1/(n:ℝ))*i = (i:ℝ)/n by ring]

-- 139:17-26 claim PowerReflectsOrder | Positive integer powers reflect order and equality on the positive half-line.
theorem example_3_2_10_a4 (p : 0 < x) (q : 0 < y) (k : n ≠ 0) :
    (x < y ↔ x^n < y^n) ∧ (x = y ↔ x^n = y^n) := by
  have h : StrictMonoOn (fun z : ℝ => z^n) (Ioi 0) :=
    fun _ u _ _ v => pow_lt_pow_left₀ v (le_of_lt u) k
  exact ⟨(h.lt_iff_lt p q).symm,(h.injOn.eq_iff p q).symm⟩

-- 139:27-30 counterexample ZeroRescaling | Multiplying both indices by zero loses the exponent, even with total division.
theorem example_3_2_10_a5_obstruction : (2:ℝ)^((1*0:ℝ)/(1*0)) ≠ (2:ℝ)^(1/(1:ℝ)) := by norm_num

-- 139:27-140:15 correction RationalRescaling | Cancel only a nonzero multiplier. Add exponents in the rational field.
theorem example_3_2_10_a5_corrected (h : 0 < a) (i j k : ℤ) (hj : j ≠ 0) (hk : k ≠ 0)
    (r s : ℚ) : a^(((i*k:ℤ):ℝ)/(j*k:ℤ)) = a^((i:ℝ)/j) ∧
    0 < a^(r:ℝ) ∧ a^(r:ℝ)*a^(s:ℝ) = a^((r+s:ℚ):ℝ) := by
  refine ⟨?_,by positivity,by rw [Rat.cast_add,Real.rpow_add h]⟩
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hk : (k:ℝ) ≠ 0)]

-- 140:16-26 claim RationalPowerOrder | Rational exponents are strictly ordered for base greater than one.
theorem example_3_2_10_a6 (h : 1 < a) :
    StrictMono (fun r : ℚ => a^(r:ℝ)) :=
  fun _ _ k => rpow_lt_rpow_of_exponent_lt h (by exact_mod_cast k)

def rationals : Set ℝ := range ((↑) : ℚ → ℝ)

-- 140:27-51 claim RationalPowerContinuity | Rational increments below the reciprocal rank are bracketed by opposite roots.
theorem example_3_2_10_a7 (h : 1 < a) (r : ℚ) :
    Tendsto (fun t : ℝ => a^t) (approach rationals r) (𝓝 (a^(r:ℝ))) ∧
    ∀ n : ℕ, ∀ p : ℚ, |(p:ℝ)| < 1/rank n →
      a^(-(1/rank n)) < a^(p:ℝ) ∧ a^(p:ℝ) < a^(1/rank n) :=
  ⟨(continuousAt_const_rpow (by linarith : a ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds,
    fun _ _ k => ⟨rpow_lt_rpow_of_exponent_lt h (abs_lt.mp k).1,
      rpow_lt_rpow_of_exponent_lt h (abs_lt.mp k).2⟩⟩

def belowPow (a x : ℝ) := (fun r => a^(r:ℝ)) '' (rationals ∩ Iio x)
def abovePow (a x : ℝ) := (fun r => a^(r:ℝ)) '' (rationals ∩ Ioi x)

-- 141:12-23 claim RationalCuts | Rational powers approach the same sharp bound from both sides.
theorem example_3_2_10_a8 (h : 1 < a) (x : ℝ) :
    IsLUB (belowPow a x) (a^x) ∧ IsGLB (abovePow a x) (a^x) ∧
    sSup (belowPow a x) = a^x ∧ sInf (abovePow a x) = a^x := by
  have c := (continuousAt_const_rpow (b := x) (by linarith : a ≠ 0)).tendsto
  have l : IsLUB (belowPow a x) (a^x) := by
    constructor
    · rintro _ ⟨r,⟨_,p⟩,rfl⟩
      exact (rpow_lt_rpow_of_exponent_lt h p).le
    intro y u
    by_contra! p
    obtain ⟨δ,d,w⟩ := Metric.eventually_nhds_iff.mp (c.eventually (eventually_gt_nhds p))
    obtain ⟨r,i,j⟩ := exists_rat_btwn (sub_lt_self x d)
    have k := w (y := (r:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    exact k.not_ge (u ⟨r,⟨⟨r,rfl⟩,j⟩,rfl⟩)
  have g : IsGLB (abovePow a x) (a^x) := by
    constructor
    · rintro _ ⟨r,⟨_,p⟩,rfl⟩
      exact (rpow_lt_rpow_of_exponent_lt h p).le
    intro y u
    by_contra! p
    obtain ⟨δ,d,w⟩ := Metric.eventually_nhds_iff.mp (c.eventually (eventually_lt_nhds p))
    obtain ⟨r,i,j⟩ := exists_rat_btwn (lt_add_of_pos_right x d)
    have k := w (y := (r:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    exact k.not_ge (u ⟨r,⟨⟨r,rfl⟩,i⟩,rfl⟩)
  obtain ⟨i,u⟩ := exists_rat_lt x
  obtain ⟨j,v⟩ := exists_rat_gt x
  exact ⟨l,g,l.csSup_eq ⟨_,i,⟨⟨i,rfl⟩,u⟩,rfl⟩,g.csInf_eq ⟨_,j,⟨⟨j,rfl⟩,v⟩,rfl⟩⟩

-- 141:24-29 claim RationalExtension | The rational limit at any real exponent realizes the lower cut.
theorem example_3_2_10_a9 (h : 1 < a) (x : ℝ) :
    accum rationals x ∧ Tendsto (fun r : ℝ => a^r) (approach rationals x) (𝓝 (sSup (belowPow a x))) := by
  rw [(example_3_2_10_a8 h x).2.2.1]
  refine ⟨accPt_principal_iff_nhdsWithin.mp (accPt_iff_nhds.mpr ?_),
    (continuousAt_const_rpow (by linarith : a ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds⟩
  intro V hv
  obtain ⟨δ,d,w⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨r,p,q⟩ := exists_rat_btwn (lt_add_of_pos_right x d)
  exact ⟨r,⟨w (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith),
    ⟨r,rfl⟩⟩,p.ne'⟩

-- 141:31-36 claim ExtendedPowerOrder | Compare real exponents via the strictly increasing extension.
theorem example_3_2_10_a10 (h : 1 < a) : StrictMono (fun t : ℝ => a^t) :=
  fun _ _ k => rpow_lt_rpow_of_exponent_lt h k

-- 141:37-142:14 claim ExtendedPowerProduct | Real exponent addition.
theorem example_3_2_10_a11 (h : 0 < a) (x y : ℝ) : a^x*a^y = a^(x+y) := (rpow_add h x y).symm

-- 142:15-28 claim ExtendedPowerContinuity | Unrestricted continuity implies the punctured limit.
theorem example_3_2_10_a12 (h : 0 < a) (x : ℝ) :
    Tendsto (fun t : ℝ => a^t) (𝓝[≠] x) (𝓝 (a^x)) :=
  (continuousAt_const_rpow h.ne').tendsto.mono_left nhdsWithin_le_nhds

-- 142:22-26 counterexample ExponentialMiscentering | The product with a vanishing factor is not the power at the center.
theorem p142_l22_obstruction : (2:ℝ)^(0:ℝ) ≠ (2:ℝ)^(0:ℝ)*(2^((0:ℝ)-0)-1) := by norm_num

-- 142:22-26 correction ExponentialCentering | Factor the difference, not the value.
theorem p142_l22_corrected (h : 0 < a) (x y : ℝ) :
    a^x-a^y = a^y*(a^(x-y)-1) := by
  rw [mul_sub,← rpow_add h,show y+(x-y)=x by ring,mul_one]

-- 142:29-143:10 claim ExponentialRange | The logarithm is a witness to every positive value.
theorem example_3_2_10_a13 (h : 0 < a) (k : a ≠ 1) :
    range (fun t : ℝ => a^t) = Ioi 0 := by
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact rpow_pos_of_pos h x,fun p => ⟨logb a y,rpow_logb h k p⟩⟩

-- 143:11-21 claim DecreasingExponential | Bases between zero and one reverse both real and rational exponent order.
theorem example_3_2_10_a14 (h : 0 < a) (k : a < 1) :
    StrictAnti (fun t : ℝ => a^t) ∧ (∀ r : ℚ, 0 < r → 0 < a^(r:ℝ) ∧ a^(r:ℝ) < 1) :=
  ⟨fun _ _ p => rpow_lt_rpow_of_exponent_gt h k p,fun r p =>
    ⟨by positivity,rpow_lt_one h.le k (by exact_mod_cast p)⟩⟩

-- 143:22-25 definition BaseExponential | The distinguished base realizes the natural exponential.
theorem definition_3_2_7 (x : ℝ) : exp 1 ^ x = exp x := exp_one_rpow x

-- 143:26-30 definition BaseLogarithm | A two-sided inverse on the stated domains.
theorem definition_3_2_8 (h : 0 < a) (k : a ≠ 1) :
    (∀ x : ℝ, logb a (a^x) = x) ∧ ∀ y : ℝ, 0 < y → a^(logb a y) = y :=
  ⟨fun _ => logb_rpow h k,fun _ p => rpow_logb h k p⟩

-- 143:31-50 definition NaturalLogarithm | Base e agrees with natural log on the positive half-line.
theorem definition_3_2_9 (p : 0 < y) : logb (exp 1) y = log y ∧ exp (log y) = y :=
  ⟨by simp [logb],exp_log p⟩

-- 144:4-5 claim LogProduct | Normalization and multiplication.
theorem example_3_2_10_b12 (h : 0 < a) (k : a ≠ 1) (p : 0 < x) (q : 0 < y) :
    logb a a = 1 ∧ logb a (x*y) = logb a x+logb a y :=
  ⟨logb_self_eq_one_iff.mpr ⟨h.ne',k,by linarith⟩,logb_mul p.ne' q.ne'⟩

-- 144:6-145:9 claim LogLimit | Restrict continuity to the punctured positive half-line.
theorem example_3_2_10_b3 (a : ℝ) (p : 0 < y) :
    Tendsto (logb a) (approach (Ioi 0) y) (𝓝 (logb a y)) :=
  (continuousAt_logb p.ne').tendsto.mono_left nhdsWithin_le_nhds

-- 144:7-8 claim LogOrder | Exact comparison in both base regimes.
theorem example_3_2_10_b4 (h : 0 < a) (p : 0 < x) (q : 0 < y) :
    (1 < a → (logb a x < logb a y ↔ x < y)) ∧
    (a < 1 → (logb a x > logb a y ↔ x < y)) :=
  ⟨fun k => logb_lt_logb_iff k p q,fun k => logb_lt_logb_iff_of_base_lt_one h k q p⟩

-- 144:9-10 claim LogRange | Every real value has a positive preimage.
theorem example_3_2_10_b5 (h : 0 < a) (k : a ≠ 1) : SurjOn (logb a) (Ioi 0) univ :=
  surjOn_logb h k

-- 144:45-48 counterexample LogWindowFailure | The negative of a positive power is too weak as a lower bound.
theorem p144_l45_obstruction : -(2:ℝ)^(1:ℝ) < 1/4 ∧ (1:ℝ)/4 < 2^(1:ℝ) ∧
    ¬(-(1:ℝ) < logb 2 (1/4)) := by
  rw [lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) (by norm_num : 0 < (1:ℝ)/4)]
  norm_num [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

-- 144:44-60 correction LogWindow | Taking the negative exponent and reversing for small bases gives the correct intervals.
theorem p144_l45_corrected (h : 0 < a) (p : 0 < x) (q : 0 < y) (ε : ℝ) :
    (1 < a → (|logb a y-logb a x| < ε ↔ a^(-ε) < y/x ∧ y/x < a^ε)) ∧
    (a < 1 → (|logb a y-logb a x| < ε ↔ a^ε < y/x ∧ y/x < a^(-ε))) := by
  rw [← logb_div q.ne' p.ne',abs_lt]
  constructor <;> intro k
  · rw [lt_logb_iff_rpow_lt k (div_pos q p),logb_lt_iff_lt_rpow k (div_pos q p)]
  rw [lt_logb_iff_rpow_lt_of_base_lt_one h k (div_pos q p),
    logb_lt_iff_lt_rpow_of_base_lt_one h k (div_pos q p),and_comm]

def reflected (a : ℝ) := ∀ x y : ℝ, 0 < y → (y = a^x ↔ x = logb a y)

lemma reflection (h : 0 < a) (k : a ≠ 1) : reflected a :=
  fun _ _ p => by rw [eq_comm,← logb_eq_iff_rpow_eq h k p,eq_comm]

-- 145:4-10 figure IncreasingReflections | The two increasing graph pairs are reflections across the diagonal.
theorem figure_3_2 : reflected (exp 1) ∧ reflected 10 ∧
    StrictMono (fun x : ℝ => exp 1^x) ∧ StrictMono (fun x : ℝ => (10:ℝ)^x) :=
  ⟨reflection (exp_pos _) (one_lt_exp_iff.mpr one_pos).ne',reflection (by norm_num) (by norm_num),
    example_3_2_10_a10 (one_lt_exp_iff.mpr one_pos),example_3_2_10_a10 (by norm_num)⟩

-- 145:11-146:4 figure DecreasingReflections | Reciprocal e and one tenth give two decreasing inverse graph pairs.
theorem figure_3_3 : reflected (1/exp 1) ∧ reflected (1/10) ∧
    StrictAnti (fun x : ℝ => (1/exp 1)^x) ∧ StrictAnti (fun x : ℝ => (1/10:ℝ)^x) := by
  have h : 1/exp 1 < 1 := by rw [div_lt_iff₀ (exp_pos _),one_mul]; exact one_lt_exp_iff.mpr one_pos
  exact ⟨reflection (by positivity) h.ne,reflection (by norm_num) (by norm_num),
    (example_3_2_10_a14 (by positivity) h).1,(example_3_2_10_a14 (by norm_num) (by norm_num)).1⟩

-- 145:15-146:30 claim LogPower | Natural powers, inverse, integer and rational specializations and the real limit identity.
theorem example_3_2_10_b6 (a : ℝ) (h : 0 < b) (n : ℕ) (k : ℤ) (q : ℚ) (x : ℝ) :
    logb a (b^n) = n*logb a b ∧ logb a b⁻¹ = -logb a b ∧
    logb a (b^k) = k*logb a b ∧ logb a (b^(q:ℝ)) = q*logb a b ∧
    Tendsto (fun t : ℝ => logb a (b^t)) (approach rationals x) (𝓝 (x*logb a b)) ∧
    logb a (b^x) = x*logb a b := by
  refine ⟨logb_pow _ _ _,logb_inv _ _,?_,logb_rpow_eq_mul_logb_of_pos h,?_,
    logb_rpow_eq_mul_logb_of_pos h⟩
  · rw [← rpow_intCast,logb_rpow_eq_mul_logb_of_pos h]
  simp_rw [logb_rpow_eq_mul_logb_of_pos h]
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _

-- 146:31-50 claim NestedPowers | Positive-base iterated powers multiply exponents, including the unit base.
theorem example_3_2_10_c (h : 0 < a) (x y : ℝ) : (a^x)^y = a^(x*y) :=
  (rpow_mul h.le x y).symm

-- 147:5-9 definition PowerFunction | On positive arguments any allowed logarithmic base gives the same power.
theorem definition_3_2_10 (h : 0 < a) (k : a ≠ 1) (p : 0 < x) (y : ℝ) :
    x^y = a^(y*logb a x) := by
  rw [← logb_rpow_eq_mul_logb_of_pos p,rpow_logb h k (rpow_pos_of_pos p _)]

-- 147:4-11 figure PowerGraphs | All five curves meet at one. Their order reverses across that abscissa.
theorem figure_3_4 (p : 0 < x) :
    (x = 1 → ∀ r : ℝ, x^r = 1) ∧ (x < 1 → StrictAnti (fun r : ℝ => x^r)) ∧
    (1 < x → StrictMono (fun r : ℝ => x^r)) ∧
    ((-1:ℝ) < -1/2 ∧ (-1:ℝ)/2 < 1 ∧ (1:ℝ) < 2 ∧ (2:ℝ) < 3) :=
  ⟨by rintro rfl r; simp,fun k => (example_3_2_10_a14 p k).1,example_3_2_10_a10,by norm_num⟩

abbrev NaturalExponents := @example_3_2_10_a1
abbrev IntegerExponents := @example_3_2_10_a2
abbrev RationalRoot := @example_3_2_10_a3
abbrev PowerReflectsOrder := @example_3_2_10_a4
abbrev ZeroRescaling := @example_3_2_10_a5_obstruction
abbrev RationalRescaling := @example_3_2_10_a5_corrected
abbrev RationalPowerOrder := @example_3_2_10_a6
abbrev RationalPowerContinuity := @example_3_2_10_a7
abbrev RationalCuts := @example_3_2_10_a8
abbrev RationalExtension := @example_3_2_10_a9
abbrev ExtendedPowerOrder := @example_3_2_10_a10
abbrev ExtendedPowerProduct := @example_3_2_10_a11
abbrev ExtendedPowerContinuity := @example_3_2_10_a12
abbrev ExponentialMiscentering := @p142_l22_obstruction
abbrev ExponentialCentering := @p142_l22_corrected
abbrev ExponentialRange := @example_3_2_10_a13
abbrev DecreasingExponential := @example_3_2_10_a14
abbrev BaseExponential := @definition_3_2_7
abbrev BaseLogarithm := @definition_3_2_8
abbrev NaturalLogarithm := @definition_3_2_9
abbrev LogProduct := @example_3_2_10_b12
abbrev LogLimit := @example_3_2_10_b3
abbrev LogOrder := @example_3_2_10_b4
abbrev LogRange := @example_3_2_10_b5
abbrev LogWindowFailure := @p144_l45_obstruction
abbrev LogWindow := @p144_l45_corrected
abbrev IncreasingReflections := @figure_3_2
abbrev DecreasingReflections := @figure_3_3
abbrev LogPower := @example_3_2_10_b6
abbrev NestedPowers := @example_3_2_10_c
abbrev PowerFunction := @definition_3_2_10
abbrev PowerGraphs := @figure_3_4

end
end Zoerich.MathematicalAnalysis1.Chapter03
