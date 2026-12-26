import Tao.Analysis2.Chapter04.TrigonometricCoefficients
import Tao.Analysis2.Chapter04.TrigonometricRatios
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 103. Use coefficients indexed by every degree, including
zero coefficients of the opposite parity, in order to apply Chapter 4
radius, recentering and termwise differentiation theorems. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Complex Set Tao.Analysis1.Chapter07
open scoped ENNReal

theorem p103_l12 : Radius cosineCoefficient = ∞ ∧ Radius sineCoefficient = ∞ := by
  exact ⟨p081_l15 0 _ _ (fun x _ => ⟨_,(p103_l12_series x).1⟩) (fun _ h => (not_top_lt h).elim),
    p081_l15 0 _ _ (fun x _ => ⟨_,(p103_l12_series x).2⟩) (fun _ h => (not_top_lt h).elim)⟩

abbrev TrigonometricInfiniteRadius := p103_l12

theorem p103_l13 : RealAnalyticOn univ Real.cos ∧ RealAnalyticOn univ Real.sin := by
  have h (f : ℝ → ℝ) (c : ℕ → ℝ) (hs : ∀ x, SumsTo (terms 0 c x) (f x)) :
      RealAnalyticOn univ f := by
    refine ⟨isOpen_univ,fun x _ => ?_⟩
    have ht : Expansion univ f 0 (|x|+1) c :=
      expansionOfSums (by positivity) (subset_univ _) (fun t _ => hs t)
    exact exercise_4_2_8_f ht (memCentered.mpr (by simp))
  exact ⟨h _ _ (fun x => (p103_l12_series x).1),h _ _ (fun x => (p103_l12_series x).2)⟩

abbrev RealTrigonometricAnalytic := p103_l13

end

end Tao.Analysis2.Chapter04
