import Tao.Analysis2.Chapter04.TrigonometricCoefficients

/-! PDF 103. Apply Exercise 4.2.8 to the two expansions at zero.
For each new center x the interval of radius |x| + 1 contains x. -/

namespace Tao.Analysis2.Chapter04

open Set

theorem p103_l13 : RealAnalyticOn univ Real.cos ∧ RealAnalyticOn univ Real.sin := by
  have analyticAt (x : ℝ) :
      RealAnalyticAt univ Real.cos x ∧ RealAnalyticAt univ Real.sin x := by
    have positive : 0 < |x| + 1 := by positivity
    have inside : x ∈ centered 0 (|x| + 1) := memCentered.mpr (by simp)
    obtain ⟨cosine, sine⟩ := trigonometricExpansionsAtZero positive
    exact ⟨exercise_4_2_8_f cosine inside, exercise_4_2_8_f sine inside⟩
  exact ⟨⟨isOpen_univ, fun x _ => (analyticAt x).1⟩,
    ⟨isOpen_univ, fun x _ => (analyticAt x).2⟩⟩

abbrev RealTrigonometricAnalytic := p103_l13

end Tao.Analysis2.Chapter04
