import Zorich.MathematicalAnalysis2.Chapter10.FiniteIncrementTheorem
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y}

-- On any segment in U the derivative supremum in (10.46) vanishes.
theorem equalOnSegmentOfZeroDifferential (domain : IsOpen U)
    (zero : ∀ z ∈ U, definition_10_3_2 U f z (0 : continuousLinearSubspace K X Y))
    {x y : X} (segment : ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x (y - x) t ∈ U) :
    f x = f y := by
  have differentiable (z : X) (inside : z ∈ U) : definition_10_3_1 U f z K :=
    ⟨(zero z inside).1, 0, (zero z inside).2⟩
  have continuous : ContinuousOn f U :=
    fun z inside => (p079_l24 (differentiable z inside)).continuousWithinAt
  have along := fun t (member : t ∈ Ioo (0 : ℝ) 1) =>
    differentiable _ (segment t (Ioo_subset_Icc_self member))
  have bound := theorem_10_4_1 domain continuous segment along
  have vanishes : segmentDerivativeSup along = 0 := by
    apply le_bot_iff.mp
    apply iSup₂_le
    intro t member
    have same : differentialAt (along t member) = 0 :=
      (proposition_10_3_1 (along t member)).unique (differentialAt_spec (along t member))
        (zero _ (segment t (Ioo_subset_Icc_self member)))
    rw [same, (formula_10_26 _).1]
    simp
  rw [vanishes, zero_mul, add_sub_cancel, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at bound
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp bound)).symm

-- PDF 96:42–45. Supplied solution. Convexity supplies the segment
-- for each pair of points, with the usual real parameter.
theorem exercise_10_4_4_a (domain : IsOpen U)
    (convex : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, segmentPoint K x (y - x) t ∈ U)
    (zero : ∀ z ∈ U, definition_10_3_2 U f z (0 : continuousLinearSubspace K X Y)) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  intro x first y second
  exact equalOnSegmentOfZeroDifferential domain zero (convex x first y second)

abbrev ConstantOnConvexSetOfZeroDerivative := @exercise_10_4_4_a

end
end Zorich.MathematicalAnalysis2.Chapter10
