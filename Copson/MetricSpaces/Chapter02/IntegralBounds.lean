import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.EReal.Basic

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter02

def intervalMeasure (lower upper : EReal) : Measure ℝ :=
  volume.restrict {x : ℝ | lower < (x : EReal) ∧ (x : EReal) < upper}

variable {lower upper : EReal} {p : ℝ} {f g : ℝ → ℝ}

theorem p032_l09 (_ordered : lower < upper) (exponent : 1 < p)
    (first : 0 ≤ᵐ[intervalMeasure lower upper] f)
    (second : 0 ≤ᵐ[intervalMeasure lower upper] g)
    (finiteFirst : MemLp f (ENNReal.ofReal p) (intervalMeasure lower upper))
    (finiteSecond : MemLp g (ENNReal.ofReal (p / (p - 1))) (intervalMeasure lower upper)) :
    let q := p / (p - 1)
    let μ := intervalMeasure lower upper
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg
    ((Real.holderConjugate_iff_eq_conjExponent exponent).mpr rfl)
    first second finiteFirst finiteSecond
abbrev IntegralHolder := @p032_l09

private lemma normOfNonnegative {μ : Measure ℝ} (positive : 0 < p) (nonnegative : 0 ≤ᵐ[μ] f)
    (finite : MemLp f (ENNReal.ofReal p) μ) :
    lpNorm f (ENNReal.ofReal p) μ = (∫ x, f x ^ p ∂μ) ^ (1 / p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr positive).ne'
      ENNReal.ofReal_ne_top finite.aestronglyMeasurable, ENNReal.toReal_ofReal positive.le, one_div]
  have equal : (∫ x, ‖f x‖ ^ p ∂μ) = ∫ x, f x ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [nonnegative] with x nonneg
    rw [Real.norm_of_nonneg nonneg]
  rw [equal]

theorem p032_l13 (_ordered : lower < upper) (exponent : 1 < p)
    (first : 0 ≤ᵐ[intervalMeasure lower upper] f)
    (second : 0 ≤ᵐ[intervalMeasure lower upper] g)
    (finiteFirst : MemLp f (ENNReal.ofReal p) (intervalMeasure lower upper))
    (finiteSecond : MemLp g (ENNReal.ofReal p) (intervalMeasure lower upper)) :
    let μ := intervalMeasure lower upper
    (∫ x, (f x + g x) ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, f x ^ p ∂μ) ^ (1 / p) + (∫ x, g x ^ p ∂μ) ^ (1 / p) := by
  have positive := zero_lt_one.trans exponent
  have atLeastOne : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal exponent.le
  have sumNonnegative : 0 ≤ᵐ[intervalMeasure lower upper] f + g := by
    filter_upwards [first, second] with x hx hy
    exact add_nonneg hx hy
  have inequality := lpNorm_add_le (g := g) finiteFirst atLeastOne
  rw [normOfNonnegative positive sumNonnegative (finiteFirst.add finiteSecond),
    normOfNonnegative positive first finiteFirst, normOfNonnegative positive second finiteSecond]
    at inequality
  exact inequality
abbrev IntegralMinkowski := @p032_l13

end Copson.MetricSpaces.Chapter02
