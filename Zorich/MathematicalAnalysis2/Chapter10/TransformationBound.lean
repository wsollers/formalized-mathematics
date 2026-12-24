import Zorich.MathematicalAnalysis2.Chapter10.TransformationNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

variable {K : Type*} [NormedField K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (A : multilinearTransformations K X Y)

-- PDF 69:45–50. A zero argument annihilates both sides.
-- Otherwise the ratio from (10.24) is at most its finite supremum.
theorem formula_10_27 (finite : definition_10_2_3 A < ∞) (x : ∀ i, X i) :
    ‖A x‖ ≤ (definition_10_2_3 A).toReal * ∏ i, ‖x i‖ := by
  by_cases zero : ∃ i, x i = 0
  · obtain ⟨i,vanishes⟩ := zero
    have productZero : (∏ j, ‖x j‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (norm_eq_zero.mpr vanishes)
    rw [A.map_coord_zero i vanishes, norm_zero, productZero, mul_zero]
  have nonzero : ∀ i, x i ≠ 0 := not_exists.mp zero
  have positive : 0 < ∏ i, ‖x i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
  have bound : ENNReal.ofReal (‖A x‖ / ∏ i, ‖x i‖) ≤ definition_10_2_3 A :=
    (formula_10_24 A).1 ⟨x, nonzero, rfl⟩
  have ratioBound := ENNReal.toReal_mono finite.ne bound
  rw [normRatioValue A x nonzero] at ratioBound
  exact (div_le_iff₀ positive).mp ratioBound

abbrev MultilinearTransformationBound := @formula_10_27

end Zorich.MathematicalAnalysis2.Chapter10
