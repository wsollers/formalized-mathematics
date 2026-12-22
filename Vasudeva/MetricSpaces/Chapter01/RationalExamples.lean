import Vasudeva.MetricSpaces.Chapter01.Completion
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Finset Filter Topology

private theorem missesIrrational {u : ℕ → ℚ} {x : ℝ} (irrational : Irrational x)
    (converges : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    CauchySeq u ∧ ¬ (∃ y, Tendsto u atTop (𝓝 y)) ∧ ¬ CompleteSpace ℚ := by
  have cauchy : CauchySeq u := by
    simpa only [Metric.cauchySeq_iff, Rat.dist_cast] using converges.cauchySeq
  have fails : ¬ (∃ y, Tendsto u atTop (𝓝 y)) := by
    rintro ⟨y, tends⟩
    exact irrational ⟨y, tendsto_nhds_unique (p062_l03.2.1.tendsto_nhds_iff.mp tends) converges⟩
  exact ⟨cauchy, fails, fun complete => by
    letI := complete
    exact fails (cauchySeq_tendsto_of_complete cauchy)⟩

def rootDigits (n : ℕ) : ℚ := (⌊Real.sqrt 2 * 10^(n+1)⌋₊ : ℚ) / 10^(n+1)

theorem example_1_4_4_i :
    Tendsto (fun n => (rootDigits n : ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
    CauchySeq rootDigits ∧ ¬ (∃ q, Tendsto rootDigits atTop (𝓝 q)) ∧ ¬ CompleteSpace ℚ := by
  have grows := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp
    (tendsto_add_atTop_nat 1)
  have tends : Tendsto (fun n => (rootDigits n : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    simpa [rootDigits, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg 2)).comp grows
  exact ⟨tends, missesIrrational irrational_sqrt_two tends⟩
abbrev IncompleteRationalDecimals := example_1_4_4_i

private theorem scaledPartial (n : ℕ) :
    ∃ k : ℕ, (n.factorial : ℝ) * (∑ i ∈ range (n+1), (1 : ℝ) / i.factorial) = k := by
  refine ⟨∑ i ∈ range (n+1), n.factorial / i.factorial, ?_⟩
  rw [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro i inside
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp inside)))
    (by positivity : (i.factorial : ℝ) ≠ 0), mul_one_div]

theorem p055_l05 : Irrational (Real.exp 1) := by
  rintro ⟨q, equality⟩
  let n := q.den + 2
  have large : 2 ≤ n := by unfold n; omega
  have positive : (0 : ℝ) < n.factorial := by positivity
  have realLarge : (2 : ℝ) ≤ n := by exact_mod_cast large
  obtain ⟨r, hr⟩ := Nat.dvd_factorial q.den_pos (show q.den ≤ n by unfold n; omega)
  have integer : (n.factorial : ℝ) * Real.exp 1 = ((r : ℤ) * q.num : ℤ) := by
    rw [← equality, Rat.cast_def, hr]
    push_cast
    have denominator : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    field_simp
  obtain ⟨k, hk⟩ := scaledPartial n
  let sum := ∑ i ∈ range (n+1), (1 : ℝ) / i.factorial
  have lower : sum < Real.exp 1 := by
    have bound := Real.sum_le_exp_of_nonneg zero_le_one (n+1+1)
    simp only [sum_range_succ (n := n+1), one_pow] at bound
    exact lt_of_lt_of_le (lt_add_of_pos_right sum (by positivity)) bound
  have upper : Real.exp 1 < sum + 1/(n.factorial : ℝ) := by
    have estimate := Real.exp_bound' zero_le_one le_rfl (Nat.succ_pos n)
    simp only [one_pow, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_add, Nat.cast_one] at estimate
    apply estimate.trans_lt
    apply add_lt_add_right
    field_simp
    nlinarith only [realLarge, sq_nonneg (n : ℝ)]
  have between : (0 : ℝ) < (n.factorial : ℝ) * Real.exp 1 - n.factorial * sum ∧
      (n.factorial : ℝ) * Real.exp 1 - n.factorial * sum < 1 := by
    constructor
    · exact sub_pos.mpr (mul_lt_mul_of_pos_left lower positive)
    · have bound := mul_lt_mul_of_pos_left upper positive
      rw [mul_add, mul_one_div_cancel positive.ne'] at bound
      linarith
  change (n.factorial : ℝ) * sum = k at hk
  rw [integer, hk] at between
  have impossible : (0 : ℤ) < r * q.num - k ∧ (r : ℤ) * q.num - k < 1 := by
    exact_mod_cast between
  omega
abbrev IrrationalEulerNumber := p055_l05

def factorialPartial (n : ℕ) : ℚ := ∑ i ∈ range (n+2), (1 : ℚ) / i.factorial

theorem p054_l37 :
    Tendsto (fun n => (factorialPartial n : ℝ)) atTop (𝓝 (Real.exp 1)) ∧
    CauchySeq factorialPartial ∧ ¬ (∃ q, Tendsto factorialPartial atTop (𝓝 q)) ∧
      ¬ CompleteSpace ℚ := by
  have tends : Tendsto (fun n => (factorialPartial n : ℝ)) atTop (𝓝 (Real.exp 1)) := by
    simpa [factorialPartial, Real.exp_eq_exp_ℝ, Function.comp_def] using
      (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  exact ⟨tends, missesIrrational p055_l05 tends⟩
abbrev RationalFactorialCounterexample := p054_l37

end Vasudeva.MetricSpaces.Chapter01
