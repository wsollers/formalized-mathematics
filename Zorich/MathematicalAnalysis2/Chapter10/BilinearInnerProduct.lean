import Zorich.MathematicalAnalysis2.Chapter10.BilinearAndTrilinear
import Zorich.MathematicalAnalysis2.Chapter10.HermitianForms

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

-- For a function of two vectors the two coordinate tests amount to
-- fixing the second argument and then fixing the first argument.
theorem bilinearOfLinearSections (B : X → X → Y)
    (left : ∀ y, definition_10_2_1 ℝ (fun x => B x y))
    (right : ∀ x, definition_10_2_1 ℝ (fun y => B x y)) :
    bilinearTransformation ℝ (fun v : Fin 2 → X => B (v 0) (v 1)) := by
  intro v
  constructor
  · simpa using left (v 1)
  · simpa using right (v 0)

-- PDF 67:15–17. The first slot is linear by the inner product
-- axioms. In the second slot conjugating a real scalar fixes it.
theorem example_10_2_6 {B : X → X → ℝ} (inner : definition_10_1_6 B) :
    bilinearTransformation ℝ (fun v : Fin 2 → X => B (v 0) (v 1)) := by
  have form : definition_10_1_5 B := inner.1
  apply bilinearOfLinearSections
  · intro y
    exact ⟨fun x z => form.additive x z y, fun c x => form.homogeneous c x y⟩
  intro x
  refine ⟨p062_l25 form x, ?_⟩
  intro c y
  rw [p062_l20 form, RCLike.conj_to_real, smul_eq_mul]

abbrev RealInnerProductIsBilinear := @example_10_2_6

end Zorich.MathematicalAnalysis2.Chapter10
