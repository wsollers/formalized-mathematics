import Tao.Analysis2.Chapter04.UniformPowerSeries
import Tao.Analysis2.Chapter04.DerivativeOnSmallerIntervals

/-! Uniform convergence to the derivative in Theorem 4.1.6(d) (PDF 80–81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set
open scoped ENNReal

variable {r : ℝ} {c : ℕ → ℝ}

theorem theorem_4_1_6_d_uniform (a : ℝ) (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a (derivativeCoefficients c))
      (deriv (PowerSeriesSum a c)) := by
  have ht := (powerSeriesMTest hr.le (derivativeSeriesAbsolute a hr.le hR)).1
  have he (x : ↥(Icc (a-r) (a+r))) :
      deriv (PowerSeriesSum a c) x = PowerSeriesSum a (derivativeCoefficients c) x :=
    (theorem_4_1_6_d (show x.val ∈ convergenceInterval a c from
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (abs_le.mpr
        ⟨by linarith [x.property.1],by linarith [x.property.2]⟩)) hR)).deriv
  intro ε hε
  obtain ⟨N,hN,hb⟩ := ht ε hε
  refine ⟨N,hN,fun n hn x => ?_⟩
  simpa only [he] using hb n hn x

abbrev UniformDerivativePowerSeries := @theorem_4_1_6_d_uniform
abbrev exercise_4_1_1_d_uniform := @theorem_4_1_6_d_uniform
abbrev VerifyUniformDerivativeSeries := @exercise_4_1_1_d_uniform

end

end Tao.Analysis2.Chapter04
