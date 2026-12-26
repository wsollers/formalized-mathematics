import Tao.Analysis2.Chapter04.IntegratedGeometric
import Tao.Analysis2.Chapter04.HarmonicEndpoints

/-! Theorem 4.5.6(e) and Exercise 4.5.5 (PDF 94–95).
Determine the radius of the logarithm series centered at one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem theorem_4_5_6_e_radius :
    Expansion (Ioi 0) seriesLog 1 1 logCoefficients ∧ Radius logCoefficients = 1 := by
  have interval : centered 1 1 = Ioo (0 : ℝ) 2 := by norm_num [centered]
  have expansion : Expansion (Ioi 0) seriesLog 1 1 logCoefficients :=
    expansionOfSums zero_lt_one (by rw [interval]; exact Ioo_subset_Ioi_self)
      (fun _ hx => theorem_4_5_6_e_series (interval ▸ hx))
  refine ⟨expansion, le_antisymm ?_ (by simpa using expansion.2.2.1)⟩
  by_contra! larger
  have absolute := theorem_4_1_6_b (a := 1) (x := 2) (c := logCoefficients)
    (by norm_num; exact larger)
  have tail := (convergenceAfterConstant (fun n => |terms 1 logCoefficients 2 n|)).mpr absolute
  have harmonic : (fun i => |terms 1 logCoefficients 2 (1+i)|) = harmonicTerm := by
    funext i
    norm_num [terms, PowerTerm, definition_4_1_1, logCoefficients, harmonicTerm,
      Nat.add_comm 1 i, abs_mul, abs_div, abs_pow, abs_of_pos (show 0 < (i : ℝ)+1 by positivity),
      one_div]
  rw [harmonic] at tail
  exact harmonicDivergence tail

abbrev LogarithmAnalyticAtOneRadius := theorem_4_5_6_e_radius

abbrev exercise_4_5_5 :=
  And.intro (@theorem_4_5_6_a_derivative) (And.intro (@theorem_4_5_6_a)
    (And.intro (@theorem_4_5_6_b) (And.intro theorem_4_5_6_c
      (And.intro (@theorem_4_5_6_d) (And.intro (@theorem_4_5_6_e) theorem_4_5_6_e_radius)))))

abbrev VerifyLogarithmProperties := exercise_4_5_5

end

end Tao.Analysis2.Chapter04
