import Tao.Analysis2.Chapter03.IntegratedPowers
import Tao.Analysis2.Chapter03.LogarithmPrimitive

/-! Example 3.6.3 (PDF 68–69). Compare two evaluations of the integral
of 1/(1−x) on [0,r], one from the uniform series and one from its primitive. -/

namespace Tao.Analysis2.Chapter03

open Filter Topology

theorem ClosedIntervalArea.unique {a b L M : ℝ} {f : ℝ → ℝ}
    (left : ClosedIntervalArea f a b L) (right : ClosedIntervalArea f a b M) : L = M := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at left right
    exact left.lower.unique right.lower
  · simp only [ClosedIntervalArea, if_neg ordered] at left right
    exact left.trans right.symm

theorem example_3_6_3 {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, r^(n+1) / ((n : ℝ)+1))
      atTop (𝓝 (-Real.log (1-r))) := by
  obtain ⟨A, area, series⟩ := p068_l62 hr hr'
  have value : A = -Real.log (1-r) := area.unique (p068_l75 hr hr').2
  rwa [← value]

abbrev LogarithmByIntegratingPowers := @example_3_6_3

end Tao.Analysis2.Chapter03
