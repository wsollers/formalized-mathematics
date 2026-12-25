import Tao.Analysis2.Chapter04.ReciprocalExpansion

/-! Exercise 4.2.7 (PDF 85). Take the ratio x/r in the geometric
series, including its constant term. This works for both signs of x. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

variable {r : ℝ}

def geometricQuotient (r x : ℝ) := r / (r-x)

theorem exercise_4_2_7_geometric (hr : 0 < r) :
    Expansion univ (geometricQuotient r) 0 r (fun n => r⁻¹^n) := by
  apply expansionOfSums hr (subset_univ _)
  intro x hx
  have inside : |x/r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    simpa using memCentered.mp hx
  have powers : terms 0 (fun n => r⁻¹^n) x = fun n => (x/r)^n := by
    funext n
    simp [terms, PowerTerm, definition_4_1_1, div_eq_mul_inv, mul_pow, mul_comm]
  have geometric := orderedGeometricSum inside
  rw [show 1-x/r = (r-x)/r by field_simp, one_div, inv_div] at geometric
  rw [powers]
  exact geometric

abbrev ScaledGeometricExpansion := @exercise_4_2_7_geometric

end

end Tao.Analysis2.Chapter04
