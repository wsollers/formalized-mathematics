import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Stirling

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Real

theorem helper_stirling_sharp {x s : ℝ} (hx : 0 < x) (hs : s < 0) :
    0 ≤ StirlingDomination x s ∧ StirlingDomination x s < exp (-(s^2)) ∧
    (0 < StirlingDomination x s ↔ -√(x/2) < s) := by
  obtain ⟨l,u⟩ := theorem_8_22_negative hx hs
  refine ⟨l,u,?_⟩
  have hp : 0 < √(2/x) := by positivity
  have one : √(2/x) * √(x/2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),show 2/x*(x/2) = 1 by field_simp,Real.sqrt_one]
  have eq : -√(x/2) < s ↔ -1 < √(2/x)*s := by
    rw [← mul_lt_mul_iff_right₀ hp,mul_neg,one]
  rw [eq]
  by_cases t : -1 < √(2/x)*s
  · exact iff_of_true (by rw [theorem_8_22_kernel hx t]; exact exp_pos _) t
  · unfold StirlingDomination stirling_dominance
    rw [if_neg t]
    exact iff_of_false (lt_irrefl _) t
noncomputable abbrev StirlingPositivityExactlyAboveCutoff := @helper_stirling_sharp

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
