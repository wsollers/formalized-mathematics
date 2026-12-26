import Tao.Analysis2.Chapter04.ComplexExponential
import Tao.Analysis2.Chapter04.ExponentialSeries
import Tao.Analysis2.Chapter04.LogarithmPowerSeries

/-! PDF 101. For a nonzero center a the standard logarithm series has
coefficients (−1)^(n+1)/(n a^n) in positive degrees. Its convergence
radius is finite for every choice of the constant coefficient. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

def p100_l65 (a : ℝ) (_ha : 0 < a) (z : ℂ) := complexExp (z * seriesLog a)

abbrev PositiveBaseComplexPower := p100_l65

theorem p100_l65_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    PositiveBaseComplexPower a ha x = ((a^x:ℝ):ℂ) := by
  rw [PositiveBaseComplexPower,p100_l65,← Complex.ofReal_mul,complexExpReal,powerAsExponential ha]

abbrev ComplexPowerExtendsReal := @p100_l65_real

def complexLogCoefficients (a b : ℂ) (n : ℕ) :=
  if n = 0 then b else (logCoefficients n : ℂ) / a^n

theorem complexLogTail (a b : ℂ) (x : ℝ) :
    dropTerms 1 (fun n => |terms 0 (coefficientNorms (complexLogCoefficients a b)) x n|) =
      dropTerms 1 (fun n => |terms 1 logCoefficients (1+x/‖a‖) n|) := by
  funext i
  simp only [dropTerms,terms,PowerTerm,definition_4_1_1,coefficientNorms,complexLogCoefficients,
    if_neg (show 1+i ≠ 0 by omega),sub_zero,add_sub_cancel_left,abs_mul,abs_norm,norm_div,
    norm_pow,p098_l46,abs_pow,abs_div,abs_abs,div_pow]
  ring

theorem p101_l04 {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    Radius (coefficientNorms (complexLogCoefficients a b)) = ENNReal.ofReal ‖a‖ := by
  have hp := (p099_l17 ha).1
  apply le_antisymm
  · by_contra! h
    have hx := theorem_4_1_6_b (a := 0) (x := ‖a‖)
      (c := coefficientNorms (complexLogCoefficients a b)) (by simpa using h)
    have ht := (drop_iff _ 1).mpr hx
    rw [complexLogTail,div_self hp.ne',show (1:ℝ)+1=2 by norm_num] at ht
    have he : dropTerms 1 (fun n => |terms 1 logCoefficients 2 n|) = unitFrac := by
      funext i
      norm_num [dropTerms,terms,PowerTerm,definition_4_1_1,logCoefficients,unitFrac,
        Nat.add_comm 1 i,abs_mul,abs_div,abs_pow,abs_of_pos (show 0 < (i:ℝ)+1 by positivity)]
    rw [he] at ht
    exact p190_l41.1 ht
  · apply radiusLowerBound 0
    intro x hx
    rw [memCentered,sub_zero] at hx
    have hv : 1 + x/‖a‖ ∈ centered 1 1 := by
      rw [memCentered,add_sub_cancel_left,abs_div,abs_norm,div_lt_one hp]
      exact hx
    have ht := theorem_4_1_6_b (theorem_4_5_6_e_radius.1.inside hv)
    apply (proposition_7_2_9 _).choose
    apply (drop_iff _ 1).mp
    rw [complexLogTail]
    exact (drop_iff _ 1).mpr ht

abbrev ComplexLogarithmSeriesRadius := @p101_l04

end

end Tao.Analysis2.Chapter04
