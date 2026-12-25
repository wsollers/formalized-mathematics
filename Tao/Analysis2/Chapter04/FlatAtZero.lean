import Tao.Analysis2.Chapter04.TaylorAtCenter
import Tao.Analysis2.Chapter04.FlatDerivatives

/-! Exercise 4.5.4 (PDF 95), cited in Remarks 4.2.9 and 4.2.11 (PDF 83–84).
Represent the successive derivatives as polynomial multiples of the
original function, then evaluate the Taylor series and compare at r/2. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter

theorem remark_4_2_11 :
    (∀ x, NumericalSeriesSumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x) 0) ∧
    ∀ r > 0, ∃ x ∈ centered 0 r,
      ¬ NumericalSeriesSumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x)
        (flatExample x) := by
  have zeroSeries (x : ℝ) :
      NumericalSeriesSumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x) 0 := by
    -- Every finite partial sum is zero because every derivative at zero vanishes.
    apply tendsto_const_nhds.congr
    intro n
    simp [terms, PowerTerm, definition_4_1_1, TaylorCoefficients, p084_l06, exercise_4_5_4_flat.2]
  refine ⟨zeroSeries, fun r positive => ?_⟩
  have inside : r/2 ∈ centered 0 r := by constructor <;> linarith
  have nonzero : 0 < flatExample (r/2) := by
    rw [flatExample, if_pos (half_pos positive)]
    exact Real.exp_pos _
  refine ⟨r/2, inside, fun agrees => ?_⟩
  exact nonzero.ne (tendsto_nhds_unique (zeroSeries _) agrees)

abbrev TaylorSeriesFailsEveryNeighborhood := remark_4_2_11

theorem exercise_4_5_4 :
    SmoothOn univ flatExample ∧ (∀ k, DerivativeOn univ flatExample k 0 = 0) ∧
      ¬ RealAnalyticAt univ flatExample 0 := by
  refine ⟨exercise_4_5_4_flat.1,exercise_4_5_4_flat.2,?_⟩
  rintro ⟨r,c,h⟩
  obtain ⟨x,hx,hn⟩ := remark_4_2_11.2 _ h.1
  exact hn ((corollary_4_2_10 h).2.2.2 _ hx)

abbrev FlatSmoothNonanalyticFunction := exercise_4_5_4

theorem remark_4_2_9 : ∃ f, SmoothOn univ f ∧ ¬ RealAnalyticOn univ f :=
  ⟨flatExample,exercise_4_5_4.1,fun h => exercise_4_5_4.2.2 (h.2 0 (mem_univ _))⟩

abbrev SmoothNeedNotBeRealAnalytic := remark_4_2_9

end

end Tao.Analysis2.Chapter04
