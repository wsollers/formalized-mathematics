import Tao.Analysis2.Chapter04.ExponentialLaws
import Tao.Analysis2.Chapter04.ComplexRatioTest
import Tao.Analysis2.Chapter04.ComplexPowerSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Definition 4.6.15 and Exercise 4.6.12 (PDF 100–101).
Absolute convergence follows by the ratio test. Multiply the series
and identify each finite diagonal by the binomial formula. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate ENNReal

def complexExpTerm (z : ℂ) (n : ℕ) := z^n / (n.factorial : ℂ)

def definition_4_6_15 (z : ℂ) := ∑' n, complexExpTerm z n

abbrev complexExp := definition_4_6_15

theorem complexExpNorm (z : ℂ) (n : ℕ) : ‖complexExpTerm z n‖ = expTerms ‖z‖ n := by
  simp [complexExpTerm,expTerms]

theorem exercise_4_6_12_absolute (z : ℂ) : Summable (fun n => ‖complexExpTerm z n‖) := by
  by_cases hz : z = 0
  · subst z
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [complexExpTerm,show n ≠ 0 by simpa using hn]
  have ht : complexRatios (complexExpTerm z) = absoluteRatios (expTerms ‖z‖) := by
    funext n
    simp only [complexRatios, norm_div, absoluteRatios, ← complexExpNorm, abs_norm]
  have hu := rootUpperLimitOfTendsto (exercise_4_5_1_ratio (p099_l17 hz).1.ne')
  have hn (n : ℕ) : complexExpTerm z n ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hz) (by exact_mod_cast (Nat.factorial_pos n).ne')
  exact ((exercise_4_6_12_ratio hn).1 (by rw [ht,hu]; norm_num)).1

abbrev ComplexExponentialAbsolute := exercise_4_6_12_absolute

theorem p100_l67 (z : ℂ) : complexSumsTo (complexExpTerm z) (complexExp z) :=
  (exercise_4_6_12_absolute z).of_norm.hasSum.tendsto_sum_nat

abbrev ComplexExponentialSum := p100_l67

theorem complexExpBinomial (z w : ℂ) (n : ℕ) :
    complexExpTerm (z+w) n = ∑ k ∈ Finset.range (n+1),
      complexExpTerm z k * complexExpTerm w (n-k) := by
  unfold complexExpTerm
  rw [add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

theorem exercise_4_6_12_add (z w : ℂ) : complexExp (z+w) = complexExp z * complexExp w := by
  unfold complexExp definition_4_6_15
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (exercise_4_6_12_absolute z) (exercise_4_6_12_absolute w)]
  exact tsum_congr (complexExpBinomial z w)

abbrev ComplexExponentialAddition := exercise_4_6_12_add
abbrev exercise_4_6_12 := And.intro (@exercise_4_6_12_ratio)
  (And.intro exercise_4_6_12_absolute exercise_4_6_12_add)
abbrev VerifyComplexExponentialLaws := exercise_4_6_12

theorem p100_l72 (z : ℂ) : complexExp (conj z) = conj (complexExp z) := by
  have h := p100_l67 z
  unfold complexSumsTo at h
  have hc := (lemma_4_6_14 h h 1).2.2.2.2.1
  apply tendsto_nhds_unique (p100_l67 (conj z))
  apply hc.congr
  intro k
  simp [complexExpTerm,map_sum]

abbrev ComplexExponentialConjugation := p100_l72

theorem complexExpBridge : complexExp = Complex.exp := by
  funext z
  rw [Complex.exp_eq_exp_ℂ]
  exact tendsto_nhds_unique (p100_l67 z) (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

/-- At a real argument the complex partial sums are the images of the
real partial sums under the continuous inclusion into ℂ. -/
theorem complexExpReal (x : ℝ) : complexExp x = seriesExp x := by
  apply tendsto_nhds_unique (p100_l67 x)
  have realLimit := (Complex.continuous_ofReal.tendsto _).comp (exponentialSum x)
  apply realLimit.congr
  intro k
  change ((∑ i ∈ Finset.range k, expTerms x i : ℝ) : ℂ) = _
  simp [expTerms, complexExpTerm]

theorem p101_l05 : Radius (fun n => ‖(reciprocalFactorial n:ℂ)‖) = ∞ := by
  have he : (fun n => ‖(reciprocalFactorial n:ℂ)‖) = reciprocalFactorial := by
    funext n
    rw [p098_l46,abs_of_nonneg (by unfold reciprocalFactorial; positivity)]
  rw [he,exponentialRadius]

abbrev ComplexExponentialInfiniteRadius := p101_l05

end

end Tao.Analysis2.Chapter04
