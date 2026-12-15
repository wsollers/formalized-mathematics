import Zoerich.MathematicalAnalysis1.Chapter05.ComplexSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Zoerich.MathematicalAnalysis1.AppendixA
noncomputable section
open Complex

-- A.5.1, Problem 6. Recover the identity by summing the two parities,
-- without appealing to the closed form of the complex exponential.
theorem problem_a_5_6_series (z : ℂ) :
    HasSum (fun n : ℕ => (I*z)^n / n.factorial) (cos z + I*sin z) ∧
      exp (I*z) = cos z + I*sin z := by
  have s : HasSum (fun n : ℕ => (I*z)^n / n.factorial) (cos z + I*sin z) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert Chapter05.p292_l80 z using 1
      funext n
      rw [mul_pow, pow_mul I, I_sq]
    · convert (Chapter05.p292_l84 z).mul_left I using 1
      funext n
      rw [mul_pow, pow_succ I, pow_mul I, I_sq]
      ring
  exact ⟨s, (Chapter05.p292_l71 (I*z)).unique s⟩
abbrev EulerBySeriesParity := @problem_a_5_6_series

theorem problem_a_5_6_pi :
    HasSum (fun n : ℕ => (I*(Real.pi:ℂ))^n / n.factorial) (-1) ∧
      exp (I*(Real.pi:ℂ)) + 1 = 0 := by
  obtain ⟨h, e⟩ := problem_a_5_6_series Real.pi
  exact ⟨by simpa using h, by rw [e]; simp⟩
abbrev EulerAtHalfTurn := @problem_a_5_6_pi

end
end Zoerich.MathematicalAnalysis1.AppendixA
