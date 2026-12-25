import Tao.Analysis2.Chapter04.TaylorCoefficients
import Tao.Analysis2.Chapter04.FlatDerivatives

/-! Exercise 4.5.4 (PDF 95), cited in Remarks 4.2.9 and 4.2.11 (PDF 83–84).
Represent the successive derivatives as polynomial multiples of the
original function, then evaluate the Taylor series and compare at r/2. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter07

theorem remark_4_2_11 :
    (∀ x, SumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x) 0) ∧
    ∀ r > 0, ∃ x ∈ centered 0 r, ¬ SumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x)
      (flatExample x) := by
  have hs (x : ℝ) : SumsTo (terms 0 (TaylorCoefficients univ flatExample 0) x) 0 := by
    apply tendsto_const_nhds.congr
    intro n
    simp [Prefix,definition_7_2_2_prefix,terms,PowerTerm,definition_4_1_1,TaylorCoefficients,
      p084_l06,exercise_4_5_4_flat.2]
  refine ⟨hs,fun r hr => ⟨r/2,by constructor <;> linarith,fun h => ?_⟩⟩
  have hp : 0 < flatExample (r/2) := by
    rw [flatExample,if_pos (half_pos hr)]
    exact Real.exp_pos _
  exact hp.ne (remark_7_2_3 (hs _) h)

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
