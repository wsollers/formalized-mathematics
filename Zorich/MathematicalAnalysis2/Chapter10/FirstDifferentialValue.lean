import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAsMultilinearMap
import Zorich.MathematicalAnalysis2.Chapter10.LinearityInDirection

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}

-- At order one, the operator constructed by iteration is the
-- unique tangent mapping from §10.3 at this point.
theorem firstDifferentialOperator (d : definition_10_3_1 U f x ℝ) :
    (definition_10_5_1 ℝ U f 1).representative x = differentialAt d :=
  (proposition_10_3_1 d).unique (tangentRepresentativeAt d) (differentialAt_spec d)

-- PDF 98:55–99:7. The one-coordinate tuple evaluates by applying
-- the operator to its sole entry. Now use (10.62).
theorem p098_l55 (domain : IsOpen U) (d : definition_10_3_1 U f x ℝ) (h : X) :
    (multilinearDifferential (K := ℝ) (U := U) (f := f) (x := x) 0 d).val (fun _ => h) =
      (differentialAt d).val h ∧
    (differentialAt d).val h = directionalValue domain d h := by
  refine ⟨?_, (directionalValueEq domain d h).symm⟩
  exact congrArg (fun A : continuousLinearSubspace ℝ X Y => A.val h)
    (firstDifferentialOperator d)

abbrev FirstDifferentialValue := @p098_l55

end
end Zorich.MathematicalAnalysis2.Chapter10
