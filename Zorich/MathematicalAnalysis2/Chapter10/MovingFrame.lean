import Zorich.MathematicalAnalysis2.Chapter10.LinearPostcomposition
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped Matrix.Norms.L2Operator

-- PDF 86:13–27. The origin is the fixed point of the body. Column i
-- gives the coordinates of the ith moving axis in the spatial frame.
abbrev FrameMatrix := Matrix (Fin 3) (Fin 3) ℝ
abbrev TopMotion := ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ

def frameMatrix (motion : TopMotion) (t : ℝ) : FrameMatrix := (motion t).val

-- A time derivative is the differential evaluated at unit time increment.
def frameVelocity {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ) : FrameMatrix :=
  (differentialAt d).val 1

-- A point with constant body coordinates x has spatial position O(t)x.
private def bodyPoint (x : Fin 3 → ℝ) :
    continuousLinearSubspace ℝ FrameMatrix (Fin 3 → ℝ) :=
  ⟨{ toFun := fun A => A.mulVec x
     map_add' := fun A B => Matrix.add_mulVec A B x
     map_smul' := fun c A => Matrix.smul_mulVec c A x },
   continuous_id.matrix_mulVec continuous_const⟩

-- Example 3 applies both to evaluation at a fixed body point and to
-- projection onto one coordinate of that point.
theorem example_10_3_8 {motion : TopMotion} {t : ℝ}
    (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ) :
    (∀ x : Fin 3 → ℝ, ∃ velocity : definition_10_3_1 Set.univ
      (fun s => (frameMatrix motion s).mulVec x) t ℝ,
        (differentialAt velocity).val 1 = (frameVelocity d).mulVec x) ∧
    (∀ i j : Fin 3, ∃ entry : definition_10_3_1 Set.univ
      (fun s => frameMatrix motion s j i) t ℝ,
        (differentialAt entry).val 1 = frameVelocity d j i) := by
  have pointVelocity (x : Fin 3 → ℝ) :
      ∃ velocity : definition_10_3_1 Set.univ (fun s => (frameMatrix motion s).mulVec x) t ℝ,
        (differentialAt velocity).val 1 = (frameVelocity d).mulVec x := by
    obtain ⟨velocity, linearPart⟩ := example_10_3_3 isOpen_univ d (bodyPoint x)
    exact ⟨velocity, congrArg (fun L : continuousLinearSubspace ℝ ℝ (Fin 3 → ℝ) =>
      L.val 1) linearPart⟩
  refine ⟨pointVelocity, ?_⟩
  intro i j
  obtain ⟨axis, axisVelocity⟩ := pointVelocity (Pi.single i 1)
  simp only [Matrix.mulVec_single_one] at axis axisVelocity
  let coordinate : continuousLinearSubspace ℝ (Fin 3 → ℝ) ℝ :=
    ⟨LinearMap.proj j, continuous_apply j⟩
  obtain ⟨entry, linearPart⟩ := example_10_3_3 isOpen_univ axis coordinate
  refine ⟨entry, ?_⟩
  have value := congrArg (fun L : continuousLinearSubspace ℝ ℝ ℝ => L.val 1) linearPart
  exact value.trans (congrFun axisVelocity j)

-- PDF 86:28–33. Forget the determinant condition in SO(3).
-- Orthogonality identifies the transpose as the inverse at every time.
theorem formula_10_40 (motion : TopMotion) (t : ℝ) :
    frameMatrix motion t * (frameMatrix motion t).transpose = 1 := by
  have orthogonal := (Matrix.mem_specialOrthogonalGroup_iff.mp (motion t).property).1
  exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp orthogonal

abbrev VelocityOfMovingFrame := @example_10_3_8
abbrev OrthogonalityOfMovingFrame := formula_10_40

end
end Zorich.MathematicalAnalysis2.Chapter10
