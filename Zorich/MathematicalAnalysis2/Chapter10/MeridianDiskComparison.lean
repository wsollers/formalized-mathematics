import Zorich.MathematicalAnalysis2.Chapter10.MeridianUpperBound

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ}

-- PDF 112:39–42. The limiting pair of disks has area π(A²+B²).
-- For any strictly greater number, a positive competitor already
-- has smaller area. Here and below divide out the factor 2π.
theorem approachDiskArea (ordered : a < b) (left : 0 < A) (right : 0 < B)
    {area : ℝ} (greater : (A ^ 2 + B ^ 2) / 2 < area) :
    ∃ g ∈ regularMeridians ordered.le A B, formula_10_71 a b meridianIntegrand g < area := by
  let excess := 2 * area - (A ^ 2 + B ^ 2)
  have positive : 0 < excess := by unfold excess; linarith
  obtain ⟨T, large⟩ := exists_gt (((b - a) ^ 2 + A ^ 2 + B ^ 2) / excess)
  have duration : 0 < T := lt_trans (by positivity) large
  obtain ⟨g, admissible, _, upper⟩ := meridianAreaCompetitor ordered left right duration
  refine ⟨g, admissible, upper.trans_lt ?_⟩
  have sinh := Real.sinh_pos_iff.mpr duration
  have height : Real.cosh T ≤ Real.sinh T + 1 := by
    rw [← sub_le_iff_le_add', Real.cosh_sub_sinh, Real.exp_le_one_iff]
    exact neg_nonpos.mpr duration.le
  have estimate (U V : ℝ) (pos : 0 < U) (other : 0 < V) :
      U * ((U * Real.cosh T - V) / Real.sinh T) ≤ U ^ 2 + U ^ 2 / T := by
    calc
      _ ≤ U * ((U * (Real.sinh T + 1)) / Real.sinh T) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((sub_le_self _ other.le).trans (mul_le_mul_of_nonneg_left height pos.le)) sinh.le) pos.le
      _ = U ^ 2 + U ^ 2 / Real.sinh T := by field_simp
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) duration
        (Real.self_le_sinh_iff.mpr duration.le)) _
  have small : ((b - a) ^ 2 + A ^ 2 + B ^ 2) / T < 2 * area - (A ^ 2 + B ^ 2) := by
    rw [div_lt_iff₀ duration, mul_comm]
    exact (div_lt_iff₀ positive).mp large
  rw [add_div, add_div] at small
  simp only [meridianEnergy, radiusRate, sub_self, sub_zero, Real.cosh_zero, mul_one]
  rw [← neg_sub (A * Real.cosh T) B, neg_div, mul_neg, sub_neg_eq_add]
  linarith [estimate A B left right, estimate B A right left]

end
end Zorich.MathematicalAnalysis2.Chapter10
