import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.CompleteField

/-! Problem 1.11.3: all three properties use one and the same rational-cut map. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open ConditionallyCompleteLinearOrderedField

variable (F : Type*) [Field F] [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F]

theorem exercise_1_11_3_a (x y : ℝ) :
    inducedOrderRingIso ℝ F (x + y) =
      inducedOrderRingIso ℝ F x + inducedOrderRingIso ℝ F y := by
  exact map_add (inducedOrderRingIso ℝ F) x y

abbrev CompleteFieldMapPreservesAddition := @exercise_1_11_3_a

theorem exercise_1_11_3_b (x y : ℝ) :
    inducedOrderRingIso ℝ F (x * y) =
      inducedOrderRingIso ℝ F x * inducedOrderRingIso ℝ F y := by
  exact map_mul (inducedOrderRingIso ℝ F) x y

abbrev CompleteFieldMapPreservesMultiplication := @exercise_1_11_3_b

theorem exercise_1_11_3_c (x y : ℝ) :
    inducedOrderRingIso ℝ F x < inducedOrderRingIso ℝ F y ↔ x < y := by
  exact map_lt_map_iff (inducedOrderRingIso ℝ F)

abbrev CompleteFieldMapReflectsOrder := @exercise_1_11_3_c

theorem exercise_1_11_3 :
    ∃ f : ℝ → F, Function.Bijective f ∧
      (∀ x y, f (x + y) = f x + f y) ∧
      (∀ x y, f (x * y) = f x * f y) ∧
      (∀ x y, f x < f y ↔ x < y) := by
  exact ⟨inducedOrderRingIso ℝ F, (inducedOrderRingIso ℝ F).toRingEquiv.bijective,
    exercise_1_11_3_a F, exercise_1_11_3_b F, exercise_1_11_3_c F⟩

abbrev RealBijectionToCompleteOrderedField := @exercise_1_11_3

end Bruckner.ElementaryRealAnalysis.Chapter01
