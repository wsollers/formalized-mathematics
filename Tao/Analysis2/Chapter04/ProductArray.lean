import Tao.Analysis2.Chapter04.ProductColumns
import Tao.Analysis2.Chapter04.RecenteringSeries

/-! Multiplication of power series (PDF 90). The two expansions converge
throughout the same open interval, hence absolutely at every point of it. -/

namespace Tao.Analysis2.Chapter04

open Chapter03 Set

variable {a r x : ℝ} {c d : ℕ → ℝ} {f g : ℝ → ℝ} {E : Set ℝ}

theorem p090_l12 (hf : Expansion E f a r c) (hg : Expansion E g a r d)
    (hx : x ∈ centered a r) :
    AbsolutelyConvergentNumericalSeries (terms a c x) ∧
    AbsolutelyConvergentNumericalSeries (terms a d x) := by
  have inside : ENNReal.ofReal |x-a| < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hf.1).mpr (memCentered.mp hx)
  -- Either radius smaller than r would force divergence inside the interval.
  have firstRadius : ENNReal.ofReal r ≤ Radius c :=
    radiusLowerBound a (fun y hy => ⟨f y, hf.2.2.2 y hy⟩)
  have secondRadius : ENNReal.ofReal r ≤ Radius d :=
    radiusLowerBound a (fun y hy => ⟨g y, hg.2.2.2 y hy⟩)
  exact ⟨theorem_4_1_6_b (inside.trans_le firstRadius),
    theorem_4_1_6_b (inside.trans_le secondRadius)⟩

abbrev AbsoluteInsideCommonInterval := @p090_l12

end Tao.Analysis2.Chapter04
