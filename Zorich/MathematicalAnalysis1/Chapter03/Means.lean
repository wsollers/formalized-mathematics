import Zorich.MathematicalAnalysis1.Chapter03.Existence
import Mathlib.NumberTheory.Bernoulli

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology

-- 126:86-95 definition PowerMean | Positive inputs with nonzero real order.
def p126_l86 (a b p : ℝ) := ((a^p+b^p)/2) ^ p⁻¹
abbrev mean := p126_l86

-- 126:96-97 claim StandardMeans | Orders one, two and minus one.
theorem p126_l96 {a b : ℝ} (x : 0 < a) (y : 0 < b) :
    mean a b 1 = (a+b)/2 ∧ mean a b 2 = Real.sqrt ((a^2+b^2)/2) ∧
    mean a b (-1) = 2*a*b/(a+b) := by
  refine ⟨by simp [mean,p126_l86],?_,?_⟩
  · simp [mean,p126_l86,Real.sqrt_eq_rpow,one_div,Real.rpow_two]
  · simp only [mean,p126_l86,inv_neg,inv_one,Real.rpow_neg_one]
    field_simp; ring

variable {a b p : ℝ}

-- 126:98-98 exercise PowerMeanBounds | Weak endpoints are necessary when the inputs coincide.
theorem exercise_3_1_6_a (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 0) :
    min a b ≤ mean a b p ∧ mean a b p ≤ max a b := by
  have l := lt_min ha hb
  have u := ha.trans_le (le_max_left a b)
  have t : 0 < (a^p+b^p)/2 := by positivity
  unfold mean p126_l86
  rcases hp.lt_or_gt with k|k
  · rw [Real.le_rpow_inv_iff_of_neg l t k,Real.rpow_inv_le_iff_of_neg t u k]
    constructor <;> linarith [Real.rpow_le_rpow_of_nonpos l (min_le_left _ _) k.le,
      Real.rpow_le_rpow_of_nonpos l (min_le_right _ _) k.le,
      Real.rpow_le_rpow_of_nonpos ha (le_max_left a b) k.le,
      Real.rpow_le_rpow_of_nonpos hb (le_max_right a b) k.le]
  · rw [Real.le_rpow_inv_iff_of_pos l.le t.le k,Real.rpow_inv_le_iff_of_pos t.le u.le k]
    constructor <;> linarith [Real.rpow_le_rpow l.le (min_le_left _ _) k.le,
      Real.rpow_le_rpow l.le (min_le_right _ _) k.le,
      Real.rpow_le_rpow ha.le (le_max_left a b) k.le,
      Real.rpow_le_rpow hb.le (le_max_right a b) k.le]

lemma meanMax (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => mean a b (rank n)) atTop (𝓝 (max a b)) := by
  have t := (corollary_3_1_2 (show (0:ℝ) < 1/2 by norm_num)).const_mul (max a b)
  rw [mul_one] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun n => ?_)
    (fun n => (exercise_3_1_6_a ha hb (rank_pos n).ne').2)
  have k := rank_pos n
  have u := ha.trans_le (le_max_left a b)
  rw [one_div (rank n),← Real.rpow_rpow_inv u.le k.ne',← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (inv_nonneg.mpr k.le)
  rcases le_total a b with h|h
  · rw [max_eq_right h]; linarith [Real.rpow_pos_of_pos ha (rank n)]
  · rw [max_eq_left h]; linarith [Real.rpow_pos_of_pos hb (rank n)]

-- 127:4-12 exercise ExtremeMeans | Positive orders select the maximum, negative orders the minimum.
theorem exercise_3_1_6_b (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => mean a b (rank n)) atTop (𝓝 (max a b)) ∧
    Tendsto (fun n => mean a b (-rank n)) atTop (𝓝 (min a b)) := by
  have t := (meanMax (inv_pos.mpr ha) (inv_pos.mpr hb)).inv₀ (by positivity)
  have e : (max a⁻¹ b⁻¹)⁻¹ = min a b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_left (by simpa [one_div] using one_div_le_one_div_of_le ha h),inv_inv]
    · rw [min_eq_right h,max_eq_right (by simpa [one_div] using one_div_le_one_div_of_le hb h),inv_inv]
  rw [e] at t
  refine ⟨meanMax ha hb,t.congr fun n => ?_⟩
  simp only [mean,p126_l86,inv_neg,Real.rpow_neg ha.le,Real.rpow_neg hb.le,
    Real.inv_rpow ha.le,Real.inv_rpow hb.le]
  rw [Real.rpow_neg (by positivity)]

-- 127:13-18 exercise NewtonSquareRoot | Exact quadratic error after one update, and an explicit geometric rate from the second term.
theorem exercise_3_1_7 (ha : 0 < a) (x : ℕ → ℝ) (h : 0 < x 0)
    (r : ∀ n, x (n+1) = (x n+a/x n)/2) :
    Tendsto x atTop (𝓝 (Real.sqrt a)) ∧
    (∀ n, x (n+1)-Real.sqrt a = (x n-Real.sqrt a)^2/(2*x n)) ∧
    ∀ n : ℕ, |x (n+1)-Real.sqrt a| ≤ (x 1-Real.sqrt a)*(1/2)^n := by
  have p (n) : 0 < x n := by
    induction n with
    | zero => exact h
    | succ n ih => rw [r]; positivity
  have e (n) : x (n+1)-Real.sqrt a = (x n-Real.sqrt a)^2/(2*x n) := by
    rw [r]; have := p n; field_simp; nlinarith [Real.sq_sqrt ha.le]
  have l (n) : 0 ≤ x (n+1)-Real.sqrt a := by rw [e]; have := p n; positivity
  have k (n : ℕ) : |x (n+1)-Real.sqrt a| ≤ (x 1-Real.sqrt a)*(1/2)^n := by
    rw [abs_of_nonneg (l n)]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [e (n+1),pow_succ (1/2 : ℝ) n,← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
      have := p (n+1)
      field_simp; nlinarith [mul_nonneg (l n) (Real.sqrt_nonneg a)]
  refine ⟨(tendsto_add_atTop_iff_nat 1).mp ?_,e,k⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (x 1-Real.sqrt a)
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact k n)

def powerSum (k n : ℕ) := ∑ i ∈ Finset.Ico 1 (n+1), (i:ℝ)^k

-- 127:19-38 exercise FirstPowerSums | The first four degrees in factored and expanded forms.
theorem exercise_3_1_8_a (n : ℕ) : let x : ℝ := n
    powerSum 0 n = x ∧ powerSum 1 n = x*(x+1)/2 ∧ powerSum 1 n = x^2/2+x/2 ∧
    powerSum 2 n = x*(x+1)*(2*x+1)/6 ∧ powerSum 2 n = x^3/3+x^2/2+x/6 ∧
    powerSum 3 n = x^2*(x+1)^2/4 ∧ powerSum 3 n = x^4/4+x^3/2+x^2/4 := by
  induction n with
  | zero => norm_num [powerSum]
  | succ n ih =>
    have t (k) : powerSum k (n+1) = powerSum k n+((n:ℝ)+1)^k := by
      simp only [powerSum,Finset.sum_Ico_succ_top (Nat.succ_pos n),Nat.cast_succ]
    simp only [t,ih.1,ih.2.1,ih.2.2.2.1,ih.2.2.2.2.2.1,Nat.cast_succ]
    all_goals repeat' first | constructor | ring

def faulhaber (k i : ℕ) : ℝ := (bernoulli' i:ℝ)*(k+1).choose i/((k:ℝ)+1)

-- 127:39-41 exercise FaulhaberPolynomial | Descending powers have explicit coefficients and nonzero top coefficient.
theorem exercise_3_1_8_a_general (k n : ℕ) :
    powerSum k n = ∑ i ∈ Finset.range (k+1), faulhaber k i*(n:ℝ)^(k+1-i) ∧
    faulhaber k 0 = 1/((k:ℝ)+1) ∧ faulhaber k 0 ≠ 0 := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (sum_Ico_pow n k)
  push_cast at h
  refine ⟨h.trans (Finset.sum_congr rfl fun i _ => by unfold faulhaber; ring),?_,?_⟩
  · simp [faulhaber]
  · simp [faulhaber]; positivity

-- 127:42-45 exercise PowerSumLimit | Divide by the top power and discard each lower power by its own limit.
theorem exercise_3_1_8_b (k : ℕ) :
    Tendsto (fun n : ℕ => powerSum k n/(n:ℝ)^(k+1)) atTop (𝓝 (1/((k:ℝ)+1))) := by
  have h (i : ℕ) : Tendsto (fun n : ℕ => faulhaber k i/(n:ℝ)^i) atTop
      (𝓝 (if i = 0 then faulhaber k 0 else 0)) := by
    by_cases t : i = 0
    · simp [t,tendsto_const_nhds]
    rw [if_neg t]
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop t).comp tendsto_natCast_atTop_atTop)
  have s := tendsto_finsetSum (Finset.range (k+1)) (fun i _ => h i)
  simp only [Finset.sum_ite_eq',Finset.mem_range,Nat.succ_pos,if_true,
    (exercise_3_1_8_a_general k 0).2.1] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(exercise_3_1_8_a_general k n).1,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have d := (Finset.mem_range.mp hi).le
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,
    ← pow_add,Nat.sub_add_cancel d]

abbrev PowerMean := @p126_l86
abbrev StandardMeans := @p126_l96
abbrev PowerMeanBounds := @exercise_3_1_6_a
abbrev ExtremeMeans := @exercise_3_1_6_b
abbrev NewtonSquareRoot := @exercise_3_1_7
abbrev FirstPowerSums := @exercise_3_1_8_a
abbrev FaulhaberPolynomial := @exercise_3_1_8_a_general
abbrev PowerSumLimit := @exercise_3_1_8_b

end
end Zorich.MathematicalAnalysis1.Chapter03
