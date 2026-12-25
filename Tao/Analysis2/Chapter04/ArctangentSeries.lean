import Tao.Analysis2.Chapter04.Arctangent
import Tao.Analysis2.Chapter04.NegativeSquareSeries

/-! Exercise 4.7.9 (PDF 105). Apply the integrated geometric series
to the primitive established in Exercise 4.7.8. -/

namespace Tao.Analysis2.Chapter04

open Set

theorem exercise_4_7_9_series {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    NumericalSeriesSumsTo (fun n => oddCoefficient n * x^(2*n+1)) (arctangent x) :=
  negativeSquareSeries (fun t => (exercise_4_7_8 t).2.2) arctangentZero hx

abbrev ArctangentPowerSeries := @exercise_4_7_9_series

end Tao.Analysis2.Chapter04
